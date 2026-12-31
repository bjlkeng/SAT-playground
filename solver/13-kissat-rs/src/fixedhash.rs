//! Not in kissat (bead SAT-playground-d96.123.12): the solver's hash maps and
//! sets, with a hasher of fixed keys.
//!
//! The standard `HashMap` and `HashSet` draw their hash keys at random in
//! every run, so the order in which a map is visited differs from run to
//! run. Where that order reaches a work charge or a choice (a loop that stops
//! at a limit or at its first find), two runs of one build differ. The
//! double-counting pass had six such maps (bead d96.123.11), and the
//! arithmetic pass's difference of two sides checked its work limit only on
//! keys it had not seen before, so near the limit the order decided where it
//! stopped (the Codex review of d96.123.12). With these types the order is
//! the same in every run of one build: `DefaultHasher` with its fixed keys,
//! the algorithm of the standard maps (SipHash 1-3), so a map costs what it
//! did. Every map of the solver is one of these, or one with a hasher of its
//! own (`structdouble`'s `Map`); `the_solver_draws_no_random_hash_keys`
//! below fails on a standard map with the random keys.
//!
//! The order still depends on the keys (a renamed formula is visited in
//! another order) and on the standard library's hasher, which may change
//! between Rust releases. Code whose result must not depend on any order
//! sorts what it visits, as before.

/// The standard hasher with fixed keys.
pub type Fixed = std::hash::BuildHasherDefault<std::collections::hash_map::DefaultHasher>;
/// `std::collections::HashMap` with the fixed hasher; make one with
/// `HashMap::default()` or `HashMap::with_capacity_and_hasher(n, Default::default())`.
pub type HashMap<K, V> = std::collections::HashMap<K, V, Fixed>;
/// `std::collections::HashSet` with the fixed hasher.
pub type HashSet<T> = std::collections::HashSet<T, Fixed>;

#[cfg(test)]
mod tests {
    use super::*;

    /// Two maps filled alike are visited alike: the order is the keys', not
    /// the run's (a standard map with the random keys fails this test with
    /// high odds on 1,000 keys).
    #[test]
    fn a_map_is_visited_in_the_same_order_every_time() {
        let fill = || {
            let mut m: HashMap<u64, u64> = HashMap::default();
            for k in 0..1000u64 {
                m.insert(k.wrapping_mul(0x9e37_79b9_7f4a_7c15), k);
            }
            m.keys().copied().collect::<Vec<u64>>()
        };
        assert_eq!(fill(), fill());
        let set = || {
            let mut s: HashSet<(i32, i32)> = HashSet::default();
            for a in -30..30 {
                s.insert((a, a * a));
            }
            s.into_iter().collect::<Vec<_>>()
        };
        assert_eq!(set(), set());
    }

    /// No source file of the solver makes a standard map or set with the
    /// random keys: no import of the standard `HashMap` or `HashSet` (a `use`
    /// statement is read whole, also when it spans lines, and a glob import
    /// of `std::collections` counts), no path to them, and none of the
    /// constructors that exist only for the random keys (`new`,
    /// `with_capacity`, `from`), outside this file. `structdouble.rs` keeps
    /// the standard types and names a hasher in every one of them (`Fixed`,
    /// or `Pass` for its `Map`): there a `HashMap` must have three type
    /// parameters and a `HashSet` two.
    #[test]
    fn the_solver_draws_no_random_hash_keys() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut files = Vec::new();
        let mut dirs = vec![root];
        while let Some(d) = dirs.pop() {
            for e in std::fs::read_dir(&d).unwrap() {
                let p = e.unwrap().path();
                if p.is_dir() {
                    dirs.push(p);
                } else if p.extension().map_or(false, |x| x == "rs") {
                    files.push(p);
                }
            }
        }
        assert!(files.len() > 20, "the solver's sources were not found");
        let mut bad = Vec::new();
        for f in &files {
            let name = f.file_name().unwrap().to_string_lossy().to_string();
            if name == "fixedhash.rs" {
                continue;
            }
            let named = name == "structdouble.rs";
            let text = std::fs::read_to_string(f).unwrap();
            let code: Vec<&str> = text.lines().map(|l| l.split("//").next().unwrap_or("")).collect();
            let mut i = 0;
            while i < code.len() {
                let line = code[i];
                let first = i;
                let t = line.trim_start();
                if t.starts_with("use ") || t.starts_with("pub use ") || t.starts_with("pub(crate) use ") {
                    let mut stmt = line.to_string();
                    while !stmt.contains(';') && i + 1 < code.len() {
                        i += 1;
                        stmt.push(' ');
                        stmt.push_str(code[i]);
                    }
                    let std_map = stmt.contains("collections")
                        && (stmt.contains("HashMap") || stmt.contains("HashSet") || stmt.contains('*'));
                    if std_map && !named {
                        bad.push(format!("{}:{}: {}", name, first + 1, stmt.trim()));
                    }
                }
                for l in &code[first..=i] {
                    let std_path = ["collections::HashMap", "collections::HashSet", "hash_map::HashMap", "hash_set::HashSet"]
                        .iter()
                        .any(|p| l.contains(p));
                    let random_only = ["HashMap::new(", "HashSet::new(", "HashMap::with_capacity(", "HashSet::with_capacity(", "HashMap::from(", "HashSet::from(", "RandomState"]
                        .iter()
                        .any(|p| l.contains(p));
                    let unnamed = named && (unnamed_hasher(l, "HashMap<", 3) || unnamed_hasher(l, "HashSet<", 2));
                    if (std_path && !named) || random_only || unnamed {
                        bad.push(format!("{}:{}: {}", name, first + 1, l.trim()));
                    }
                }
                i += 1;
            }
        }
        assert!(bad.is_empty(), "standard hash maps with random keys:\n{}", bad.join("\n"));
    }

    /// Whether a use of `ty` (`HashMap<` or `HashSet<`) on this line has fewer
    /// than `want` type parameters, so that the default, random hasher fills
    /// the last one. A line that ends before the parameters close counts as
    /// such a use.
    fn unnamed_hasher(line: &str, ty: &str, want: usize) -> bool {
        let mut from = 0;
        while let Some(at) = line[from..].find(ty) {
            let start = from + at + ty.len();
            let (mut depth, mut params, mut closed) = (0usize, 1usize, false);
            let b = line.as_bytes();
            for j in start..b.len() {
                match b[j] {
                    b'<' | b'(' | b'[' => depth += 1,
                    b'>' if j > 0 && b[j - 1] == b'-' => {}
                    b'>' if depth == 0 => {
                        closed = true;
                        break;
                    }
                    b'>' | b')' | b']' => depth = depth.saturating_sub(1),
                    b',' if depth == 0 => params += 1,
                    _ => {}
                }
            }
            if !closed || params < want {
                return true;
            }
            from = start;
        }
        false
    }

    /// The scan above, on lines it must refuse and lines it must let through.
    #[test]
    fn the_scan_tells_a_named_hasher_from_the_default() {
        assert!(unnamed_hasher("let m: HashMap<u32, u32> = HashMap::default();", "HashMap<", 3));
        assert!(unnamed_hasher("cnt: HashMap<Lit, (u32, u32)>,", "HashMap<", 3));
        assert!(!unnamed_hasher("cnt: HashMap<Lit, (u32, u32), Fixed>,", "HashMap<", 3));
        assert!(!unnamed_hasher("type Map = HashMap<u64, u32, std::hash::BuildHasherDefault<Pass>>;", "HashMap<", 3));
        assert!(!unnamed_hasher("fn f<K, V, S>(m: &mut HashMap<K, V, S>) {}", "HashMap<", 3));
        assert!(unnamed_hasher("let s: HashSet<u32> = HashSet::default();", "HashSet<", 2));
        assert!(!unnamed_hasher("let s: HashSet<u32, Fixed> = HashSet::default();", "HashSet<", 2));
        assert!(unnamed_hasher("let m: HashMap<Vec<u32>, u32> = x;", "HashMap<", 3));
        assert!(!unnamed_hasher("let m: HashMap<Vec<u32>, Box<dyn Fn() -> u32>, Fixed> = x;", "HashMap<", 3));
        assert!(unnamed_hasher("let m: HashMap<[u32; 2], (u8, u8)> = x;", "HashMap<", 3));
        assert!(!unnamed_hasher("let m: HashMap<[u32; 2], (u8, u8), Fixed> = x;", "HashMap<", 3));
    }
}
