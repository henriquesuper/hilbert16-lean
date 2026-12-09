#!/usr/bin/env python3
"""Generates the four trust-diagram SVGs (en/pt, light/dark). Static SVG only."""
from xml.sax.saxutils import escape

FONT = "-apple-system, &quot;Segoe UI&quot;, Helvetica, Arial, sans-serif"
W, H = 400, 934
BX, BW = 40, 300            # item boxes
GX, GW = 12, 348            # group frames
RAIL_R, RAIL_L = 381, 26
CX = BX + BW / 2

THEMES = {
    "light": dict(text="#1f2328", sub="#59636e", line="#59636e", item="#ffffff",
                  hand=("#9a6700", "#fff8c5", "#7d4e00"),
                  untr=("#0969da", "#ddf4ff", "#0550ae"),
                  mach=("#1a7f37", "#dafbe1", "#116329"),
                  pend=("#8250df", "#fbefff", "#6639ba"),
                  neut=("#59636e", "#f6f8fa", "#1f2328")),
    "dark": dict(text="#f0f6fc", sub="#9198a1", line="#9198a1", item="#0d1117",
                 hand=("#d29922", "#272115", "#e3b341"),
                 untr=("#4493f8", "#121d2f", "#79c0ff"),
                 mach=("#3fb950", "#12261e", "#56d364"),
                 pend=("#ab7df8", "#1e1730", "#d2a8ff"),
                 neut=("#9198a1", "#151b23", "#f0f6fc")),
}

CHECKERS = ["con-ron, con-leche, nanoda, leanchecker,",
            "leanchecker-paranoid, lean4lean, lake check"]

LANGS = {
    "en": dict(
        title="What the trust in the proof rests on",
        pend=("Qualified human review", "pending"),
        hand="Must be read and reviewed by hand",
        defs=("Definitions", "Basic.lean, yuZengSystem"),
        final=("Final statements", "YuZengFinal.lean"),
        robust=("Other definitions of a limit cycle", "Robust/ (v1.1.0)"),
        untr="Untrusted",
        gen=("Python generators", "cert/"),
        cert=("Certificate data", "dyadic balls as Lean literals"),
        mach="Checked by machine",
        kernel=("Lean kernel", "lake build, decide +kernel"),
        export=("NDJSON export", "leanexport"),
        ext="External checkers",
        comp="lake comparator",
        chal=("Comparator challenges", "lean/Challenge/"),
    ),
    "pt": dict(
        title="Em que se apoia a confiança na prova",
        pend=("Revisão humana qualificada", "pendente"),
        hand="Precisa ser lido e revisado à mão",
        defs=("Definições", "Basic.lean, yuZengSystem"),
        final=("Enunciados finais", "YuZengFinal.lean"),
        robust=("Outras definições de ciclo limite", "Robust/ (v1.1.0)"),
        untr="Não confiável",
        gen=("Geradores em Python", "cert/"),
        cert=("Dados dos certificados", "bolas diádicas como literais do Lean"),
        mach="Conferido por máquina",
        kernel=("Núcleo do Lean", "lake build, decide +kernel"),
        export=("Export NDJSON", "leanexport"),
        ext="Verificadores externos",
        comp="lake comparator",
        chal=("Desafios do Comparator", "lean/Challenge/"),
    ),
}

ALT = {
    "en": ("Diagram of what the trust in the proof rests on. "
           "Untrusted: Python generators (cert/) produce the certificate data (dyadic balls as Lean literals). "
           "Must be read and reviewed by hand: the definitions (Basic.lean, yuZengSystem), the final statements "
           "(YuZengFinal.lean) and the other definitions of a limit cycle (Robust/, v1.1.0). A qualified human "
           "review of this group is pending. "
           "Checked by machine: the Lean kernel (lake build, decide +kernel) receives the certificate data and the "
           "three hand-reviewed items and feeds the NDJSON export (leanexport). The export goes to the external "
           "checkers (con-ron, con-leche, nanoda, leanchecker, leanchecker-paranoid, lean4lean, lake check) and to "
           "lake comparator. The Comparator challenges (lean/Challenge/), outside the groups, also go to lake comparator."),
    "pt": ("Diagrama do que sustenta a confiança na prova. "
           "Não confiável: os geradores em Python (cert/) produzem os dados dos certificados (bolas diádicas como "
           "literais do Lean). "
           "Precisa ser lido e revisado à mão: as definições (Basic.lean, yuZengSystem), os enunciados finais "
           "(YuZengFinal.lean) e as outras definições de ciclo limite (Robust/, v1.1.0). A revisão humana "
           "qualificada desse grupo está pendente. "
           "Conferido por máquina: o núcleo do Lean (lake build, decide +kernel) recebe os dados dos certificados e "
           "os três itens revisados à mão e alimenta o export NDJSON (leanexport). O export vai para os verificadores "
           "externos (con-ron, con-leche, nanoda, leanchecker, leanchecker-paranoid, lean4lean, lake check) e para o "
           "lake comparator. Os desafios do Comparator (lean/Challenge/), fora dos grupos, também vão para o lake comparator."),
}


def build(lang, theme):
    L, T = LANGS[lang], THEMES[theme]
    o = []
    a = o.append

    def text(x, y, s, size, fill, weight=400, anchor="middle"):
        a(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" fill="{fill}" '
          f'text-anchor="{anchor}">{escape(s)}</text>')

    def head(x, y, d, color):  # arrow head with tip at (x, y); d in u/d/l/r
        s = 5
        pts = {"d": [(x, y), (x - s, y - 9), (x + s, y - 9)],
               "u": [(x, y), (x - s, y + 9), (x + s, y + 9)],
               "l": [(x, y), (x + 9, y - s), (x + 9, y + s)],
               "r": [(x, y), (x - 9, y - s), (x - 9, y + s)]}[d]
        a(f'<polygon points="{" ".join(f"{p},{q}" for p, q in pts)}" fill="{color}"/>')

    def line(pts, color, dash=None):
        d = "M" + " L".join(f"{p} {q}" for p, q in pts)
        extra = f' stroke-dasharray="{dash}"' if dash else ""
        a(f'<path d="{d}" fill="none" stroke="{color}" stroke-width="1.6" stroke-linejoin="round"{extra}/>')

    def group(y, h, key, label, icon, sw, dash=None, cap=None):
        b, f, ht = T[key]
        extra = (f' stroke-dasharray="{dash}"' if dash else "") + (f' stroke-linecap="{cap}"' if cap else "")
        a(f'<rect x="{GX}" y="{y}" width="{GW}" height="{h}" rx="12" fill="{f}" stroke="{b}" '
          f'stroke-width="{sw}"{extra}/>')
        a(f'<g transform="translate({GX + 14} {y + 11})" fill="none" stroke="{ht}" stroke-width="1.6" '
          f'stroke-linecap="round" stroke-linejoin="round">{icon(ht)}</g>')
        text(GX + 38, y + 24, label, 13.5, ht, 700, "start")

    def item(y, h, key, title, subs=(), sw=1.3):
        b = T[key][0]
        a(f'<rect x="{BX}" y="{y}" width="{BW}" height="{h}" rx="8" fill="{T["item"]}" stroke="{b}" '
          f'stroke-width="{sw}"/>')
        n = len(subs)
        ty = y + h / 2 + 5 - 9 * n
        text(CX, ty, title, 15, T["text"], 600)
        for i, s in enumerate(subs):
            text(CX, ty + 18 + 16 * i, s, 12.5, T["sub"])

    eye = lambda c: ('<path d="M0.5 8 C3.5 2.5 12.5 2.5 15.5 8 C12.5 13.5 3.5 13.5 0.5 8 Z"/>'
                     f'<circle cx="8" cy="8" r="2.3" fill="{c}" stroke="none"/>')
    code = lambda c: '<path d="M5 4 L1 8 L5 12"/><path d="M11 4 L15 8 L11 12"/><path d="M9.4 2.5 L6.6 13.5"/>'
    check = lambda c: '<circle cx="8" cy="8" r="7.2"/><path d="M4.6 8.3 L7.1 10.7 L11.5 5.6"/>'
    clock = lambda c: '<circle cx="8" cy="8" r="7.2"/><path d="M8 4 L8 8 L10.8 9.8"/>'

    a(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" role="img" '
      f'aria-labelledby="t d" font-family="{FONT}">')
    a(f'<title id="t">{escape(L["title"])}</title>')
    a(f'<desc id="d">{escape(ALT[lang])}</desc>')
    ln = T["line"]

    # pending review (dashed pill) -> hand group
    pb, pf, pt = T["pend"]
    a(f'<rect x="50" y="10" width="280" height="52" rx="26" fill="{pf}" stroke="{pb}" stroke-width="1.8" '
      f'stroke-dasharray="7 5"/>')
    a(f'<g transform="translate(68 28)" fill="none" stroke="{pt}" stroke-width="1.6" stroke-linecap="round" '
      f'stroke-linejoin="round">{clock(pt)}</g>')
    text(204, 32, L["pend"][0], 14.5, T["text"], 600)
    text(204, 50, L["pend"][1], 12.5, pt, 600)
    line([(CX, 62), (CX, 80)], pb, "5 4")
    head(CX, 88, "d", pb)

    # hand group
    group(88, 228, "hand", L["hand"], eye, 2.6)
    ys = [126, 188, 250]
    for y, k in zip(ys, ("defs", "final", "robust")):
        item(y, 52, "hand", L[k][0], [L[k][1]], sw=2)

    # untrusted group
    group(332, 178, "untr", L["untr"], code, 2, dash="0.1 5.2", cap="round")
    item(370, 52, "untr", L["gen"][0], [L["gen"][1]])
    line([(CX, 422), (CX, 436)], ln); head(CX, 444, "d", ln)
    item(444, 52, "untr", L["cert"][0], [L["cert"][1]])

    # machine group
    group(526, 330, "mach", L["mach"], check, 1.6)
    item(564, 52, "mach", L["kernel"][0], [L["kernel"][1]])
    line([(CX, 616), (CX, 630)], ln); head(CX, 638, "d", ln)
    item(638, 52, "mach", L["export"][0], [L["export"][1]])
    line([(CX, 690), (CX, 704)], ln); head(CX, 712, "d", ln)
    item(712, 70, "mach", L["ext"], CHECKERS)
    item(802, 40, "mach", L["comp"])
    line([(BX, 664), (RAIL_L, 664), (RAIL_L, 822), (BX - 8, 822)], ln); head(BX, 822, "r", ln)

    # right rail: four inputs of the kernel
    for y in [y + 26 for y in ys] + [470]:
        line([(BX + BW, y), (RAIL_R, y)], ln)
    for y in [y + 26 for y in ys[1:]] + [470]:
        a(f'<circle cx="{RAIL_R}" cy="{y}" r="2.6" fill="{ln}"/>')
    line([(RAIL_R, ys[0] + 26), (RAIL_R, 590), (BX + BW + 8, 590)], ln); head(BX + BW, 590, "l", ln)

    # comparator challenges (outside groups) -> lake comparator
    nb, nf, _ = T["neut"]
    a(f'<rect x="{BX}" y="876" width="{BW}" height="52" rx="8" fill="{nf}" stroke="{nb}" stroke-width="1.3"/>')
    text(CX, 898, L["chal"][0], 15, T["text"], 600)
    text(CX, 916, L["chal"][1], 12.5, T["sub"])
    line([(CX, 876), (CX, 850)], ln); head(CX, 842, "u", ln)

    a("</svg>")
    return "\n".join(o) + "\n"


for lang in LANGS:
    for theme in THEMES:
        name = f"trust-{lang}-{theme}.svg"
        open(name, "w", encoding="utf-8").write(build(lang, theme))
    open(f"alt-{lang}.txt", "w", encoding="utf-8").write(ALT[lang] + "\n")
