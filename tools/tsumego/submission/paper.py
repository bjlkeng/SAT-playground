"""Typeset the one-page competition description with embedded fonts and vector diagrams."""
import csv
import os
from pathlib import Path

from reportlab.lib.enums import TA_JUSTIFY, TA_LEFT
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[2] / 'output/pdf/go-tsumego.pdf'
TITLE = 'Constructing Forced Captures in Go with SAT'
AUTHOR = 'Brian Keng'
WIDTH = 252
FONTS = Path(os.environ.get('SERIF_DIR', '/usr/share/fonts/truetype/liberation'))


def fonts():
    for name, face in [('R', 'Regular'), ('I', 'Italic'), ('B', 'Bold'), ('BI', 'BoldItalic')]:
        pdfmetrics.registerFont(TTFont(name, FONTS / f'LiberationSerif-{face}.ttf'))
    pdfmetrics.registerFont(TTFont('Math', '/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf'))
    pdfmetrics.registerFontFamily('R', normal='R', bold='B', italic='I', boldItalic='BI')


def diagram(c, y):
    """Show one setup, then the two possible points of capture."""
    for panel, label in enumerate(('Setup', 'White passes', 'White extends')):
        x = 10 + 86 * panel
        step = 13
        c.setLineWidth(.45)
        c.setFont('R', 7.5)
        for i in range(5):
            u = x + i * step
            v = y - i * step
            c.line(x, v, x + 4 * step, v)
            c.line(u, y, u, y - 4 * step)
            c.drawCentredString(u, y + 8, 'ABCDE'[i])
            c.drawCentredString(x - 9, v - 2.4, str(5-i))

        def stone(col, row, white, mark=''):
            u, v = x + col * step, y - row * step
            c.setFillGray(int(white))
            c.setLineWidth(.8)
            c.circle(u, v, 5.65, fill=1)
            c.setFont('B', 8.5)
            c.setFillGray(int(not white))
            c.drawCentredString(u, v-2.75, mark)
            c.setFillGray(0)

        for col in (1, 2):
            for row in (1, 3):
                stone(col, row, False)
        stone(2, 2, True)
        if panel:
            stone(3, 2, False, '1')
            if panel == 2:
                stone(1, 2, True, '2')
            u, v = x + (2-panel)*step, y - 2*step
            c.setLineWidth(1.25)
            c.line(u-3, v-3, u+3, v+3)
            c.line(u+3, v-3, u-3, v+3)
        c.setFont('I', 8.5)
        c.drawCentredString(x+26, y-66, label)


def size_table(c, y):
    with (HERE.parent / 'competition.tsv').open() as f:
        data = list(csv.DictReader(f, delimiter='\t'))
    c.setFont('R', 8)
    c.drawCentredString(WIDTH/2, y, 'TABLE I')
    c.drawCentredString(WIDTH/2, y-10, 'BOARD WIDTH AND FORMULA SIZE BY MOVE LIMIT')
    y -= 17
    c.setLineWidth(.65)
    c.line(0, y, WIDTH, y)
    c.setFont('R', 8.5)
    for x, name in zip((10, 42, 83, 145, 219), ('D', 'Files', 'Width', 'Variables (M)', 'Clauses (M)')):
        c.drawCentredString(x, y-9, name)
    c.setLineWidth(.32)
    c.line(0, y-13, WIDTH, y-13)

    def span(values, scale=False):
        ends = sorted({min(values), max(values)})
        return '–'.join(f'{v/1e6:.1f}' if scale else str(v) for v in ends)

    for i, d in enumerate(sorted({int(r['moves']) for r in data})):
        group = [r for r in data if int(r['moves']) == d]
        sides = {len((HERE.parent / 'boards' / (r['board'] + '.txt')).read_text().splitlines())
                 for r in group}
        line = [str(d), str(len(group)), span(sides)]
        for field in ['variables', 'clauses']:
            values = {int(r[field]) for r in group}
            line.append(span(values, scale=True))
        for x, text in zip((10, 42, 83, 145, 219), line):
            c.drawCentredString(x, y-23-10*i, text)
    c.setLineWidth(.65)
    c.line(0, y-57, WIDTH, y-57)


def main():
    fonts()
    PAPER.parent.mkdir(parents=True, exist_ok=True)
    # Use the release time of the recorded benchmark manifest for reproducible metadata.
    os.environ.setdefault('SOURCE_DATE_EPOCH', '1798396515')
    c = Canvas(str(PAPER), pagesize=(612, 792), initialFontName='R',
               invariant=1, pageCompression=1, lang='en-US')
    c.setCreator('SAT-playground')
    c.setTitle(TITLE)
    c.setAuthor(AUTHOR)
    c.setSubject('Benchmark family for the SAT Competition Main Track')
    c.setFont('R', 24)
    c.drawCentredString(306, 720, TITLE)
    c.setFont('R', 12)
    c.drawCentredString(306, 694, AUTHOR)
    c.setFont('I', 10)
    c.drawCentredString(306, 680, 'SAT-playground')

    def section(label):
        nonlocal top
        top -= 17
        c.setFont('R', 9)
        c.drawCentredString(WIDTH/2, top, label)
        top -= 6

    def paragraph(text, size=10, leading=12, indent=10, align=TA_JUSTIFY):
        nonlocal top
        style = ParagraphStyle('text', fontName='R', fontSize=size, leading=leading,
                               firstLineIndent=indent, alignment=align, splitLongWords=False)
        p = Paragraph(' '.join(text.split()), style)
        _, h = p.wrap(WIDTH, 792)
        top -= h
        p.drawOn(c, 0, top)

    c.translate(46, 0)
    top = 655
    paragraph("""<b><i>Abstract</i>—Can a player construct a winning position in Go
        before play begins? We present 20 SAT instances in which Black chooses
        a limited number of setup stones and then must force a capture by a
        fixed deadline. A model specifies both a setup and a strategy against
        every legal defense. The family contains ten satisfiable and ten
        unsatisfiable formulas.</b>""", 9, 10.5, 0)
    section('I. THE CAPTURE PROBLEM')
    paragraph("""A <i>tsumego</i> is a life-and-death problem in Go. Our
        construction starts from a square board with one marked white stone.
        Black may place up to <i>K</i> stones on designated empty points before
        taking the first turn. Black must then capture the marked stone within
        <i>D</i> Black moves. Failure to meet the deadline leaves the question
        of eventual survival open.""")
    paragraph("""Orthogonally adjacent stones of one color form a chain.
        Its liberties are the empty points adjacent to it. Every chain must
        have a liberty after setup. A move removes opposing chains with no
        liberties before testing the moving chain for suicide. We forbid
        suicide and immediate repetition of the position from before the
        opponent’s last move (simple ko). Two passes end play.""")
    top -= 21
    diagram(c, top)
    top -= 73
    paragraph("""Fig. 1. The target is C3. Black opens at D3 (1). Crosses mark the
        winning continuation after a pass or the extension at B3 (2).""", 8, 9.5, 0)
    top -= 7
    paragraph("""In Fig. 1, Black adds B4 and B2 to the fixed stones at C4
        and C2. Playing D3 leaves White one liberty at B3. If White passes,
        Black captures at B3. If White plays B3, the enlarged chain has just
        one liberty at A3. Black must now play A3. Either way, Black wins
        within two moves.""")
    section('II. ENCODING A STRATEGY')
    paragraph("""We assign one Boolean variable to each setup point.
        A sequential counter records whether at least <i>j</i> of the first
        <i>i</i> variables are true. Forbidding a count of <i>K</i> + 1
        enforces the budget. Each active Black turn before the last selects
        exactly one legal placement. A Black pass cannot force capture
        because White could also pass and end play.""")
    paragraph("""For each White reply <i>r</i>, including pass, let <i>H</i>
        mean the turn is reached with the target still present, <i>Lᵣ</i> that
        the reply is legal, and <i>Wᵣ</i> that Black can force capture from
        the resulting position. We require""")
    top -= 15
    c.setFont('Math', 10)
    c.drawCentredString(WIDTH/2, top, '¬H  ∨  ¬Lᵣ  ∨  Wᵣ .')
    left = top
    c.translate(268, 0)
    top = 655
    paragraph("""For example, in Fig. 1 the pass and B3 branches both
        require a win. They share the variables for Black’s setup and
        opening. Subsequent choices depend only on the replies observed
        so far. Conjoining the conditions for all replies implements
        universal quantification over defenses in ordinary conjunctive
        normal form (CNF).""")
    paragraph("""Circuits test reachability to a liberty through stones
        of one color. Each distinct AND gate gets one variable and clauses
        for both directions. If the target survives, so do all stones known
        to belong to its chain. We skip replies on those occupied points.""")
    paragraph("""With one Black move left, a surviving target is capturable
        exactly when it has one liberty. Since White can pass, this must
        already hold before the last defense. We explicitly test an extension
        and a possible ko recapture.
        The remaining defenses can help only by capturing an adjacent black
        chain. A circuit checks whether any such chain has a sole liberty
        outside the points already tested.""")
    section('III. GENERATION AND VALIDATION')
    paragraph("""We designed 18 diagrams with different chain shapes
        and 12 to 248 candidate setup points. The generator [1] takes
        a diagram, a budget <i>K</i> and a deadline <i>D</i>. Two pairs differ
        only in <i>K</i>. In each, one extra setup stone changes the answer.
        The two 7 × 7 formulas in one such pair differ in size by just 33
        clauses. Table I groups instances by deadline.""")
    top -= 14
    size_table(c, top)
    top -= 81
    paragraph("""We selected instances using single-core trials. MiniSat
        solved none within a minute. Our Rust solver solved 17 within an
        hour per instance. We checked each model against every clause, then
        tested the setup and opening against all legal defenses by direct
        play. For each unsatisfiable formula we checked a refutation of a
        subset of its clauses with DRAT-trim [2]. Any model of the full
        formula would also have to satisfy that subset.""")
    section('REFERENCES')
    paragraph("""[1] B. Keng, “Go capture benchmark generator,” <i>SAT-playground</i>,
        rev. d632efe, 2026.
        <link href="https://github.com/bjlkeng/SAT-playground/tree/d632efe5b985a31fec651db425eebe33c86609f3/tools/tsumego">github.com/bjlkeng/SAT-playground/tree/d632efe/tools/tsumego</link>.""",
        8, 9.5, 0, TA_LEFT)
    top -= 2
    paragraph("""[2] N. Wetzler, M. J. H. Heule, and W. A. Hunt, Jr.,
        <link href="https://doi.org/10.1007/978-3-319-09284-3_31">“DRAT-trim: Efficient checking and trimming using expressive clausal proofs,”</link>
        in <i>Proc. SAT</i>, 2014, pp. 422–429.""", 8, 9.5, 0, TA_LEFT)
    if min(left, top) < 71 or abs(left - top) > 14:
        raise ValueError(f'Check column lengths before publishing ({left}, {top})')
    print(f'Bottom margins in points, left {left:.1f}, right {top:.1f}')
    c.showPage()
    c.save()


if __name__ == '__main__':
    main()
