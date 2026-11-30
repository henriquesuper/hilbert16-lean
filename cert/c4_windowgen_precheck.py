#!/usr/bin/env python3
"""Ciclo 4: pré-checagem do windowGen nos 9 trechos (não confiável; stdlib pura; determinística).

Para cada trecho n lê, de cert/c4_leg{n}.jsonl (trechos 1, 4–9; 2–3: cert/m6_c4_leg{n}.jsonl), o QF conjugado e escalado do trecho (header "QB", coordenadas
u com permutação com sinal, kappa do trecho) e o registro pair_cross (_winData: D1, D2 = hulls das formas de
ordem 2 no instante de cruzamento, B = caixa de posição ali).  Emula com a aritmética de bolas do Lean
(Num/Ball.lean B.add/B.neg/B.sub/B.mul, p = 128, a mesma emulação de cert/c4_tube_precheck.py):

 1. Fb = fieldB p QB B  (ordem dos termos de QF.field, Ode/AffTube.lean);  exige F1 < 0 em B:  (Fb.1).negB.
 2. Razão R = F2/F1 sobre pares em B x B, SEM divisão em bolas: dados Rl, Rh diádicos (2^-p, arredondados para
    fora a partir dos extremos exatos das bolas), e as checagens booleanas
        nonnegB (Rl*F1 - F2)   e   nonnegB (F2 - Rh*F1)
    (com F1 < 0 equivalem a Rl <= f2/f1 <= Rh para todo f1 em F1, f2 em F2, independentes => vale sobre pares).
 3. Rb = bola de centro floor((Rl+Rh)/2) e raio que cobre [Rl, Rh];  PB = B.sub D2 (B.mul Rb D1);
    [P] = [lo PB, hi PB] (s2 = +1 em todos os trechos, sem troca de sinal).
 4. Confere: sinal certo (o mesmo do campo "orient" do registro image), contém a inclinação medida (secante
    das corridas de ponto: (P(hi) - P(lo)) / (hi - lo), com os raios das bolas de cruzamento), e o produto
    dos 9 intervalos fica dentro de (0, 1).  Compara também com o [m, M] exato gravado pelo gerador.
Uso: c4_windowgen_precheck.py [--json SAIDA]
"""
import json, os, sys
from fractions import Fraction as Fr
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
from c4_tube_precheck import add, neg, sub, mul, zval, posB, negB, lo, hi, toB, P


def leg_jsonl(n):
    """Valid data: cert/c4_leg{n}.jsonl (legs 1, 4-9, notes/c4_legs.md); legs 2-3: cert/m6_c4_leg{n}.jsonl."""
    f = os.path.join(D, "c4_leg%d.jsonl" % n)
    return f if os.path.exists(f) else os.path.join(D, "m6_c4_leg%d.jsonl" % n)

def nonnegB(b): return zval(b) - b[2] >= 0           # = nonnegB de Num/Ball (lo >= 0)
def dy(z): return (z < 0, abs(z), 0)                  # bola diádica pontual z / 2^p
def fieldB(Q, X):
    x, y = X; xx, xy, yy = mul(x, x), mul(x, y), mul(y, y)
    def row(c): return add(add(add(add(mul(c[0], x), mul(c[1], y)), mul(c[2], xx)), mul(c[3], xy)), mul(c[4], yy))
    return row(Q[0]), row(Q[1])
def fl(q): return float(q)
def imul(a, b):
    ps = [x * y for x in a for y in b]; return (min(ps), max(ps))

def main():
    out = dict(legs=[]); prod = (Fr(1), Fr(1)); prod_gen = (Fr(1), Fr(1)); worst = {}
    def upd(key, val, info):
        if key not in worst or val < worst[key][0]: worst[key] = (val, info)
    for n in range(1, 10):
        R = [json.loads(l) for l in open(leg_jsonl(n))]
        h = R[0]; kap = h["kappa"]; qb = [toB(b) for b in h["QB"]]; Q = (qb[:5], qb[5:])
        pc = next(r for r in R if r["kind"] == "pair_cross"); img = next(r for r in R if r["kind"] == "image")
        B = (toB(pc["B"][0]), toB(pc["B"][1])); D1, D2 = toB(pc["D1"]), toB(pc["D2"])
        F1, F2 = fieldB(Q, B)
        f1neg = negB(F1)
        # Rl, Rh a partir dos extremos exatos (arredondamento para fora em 2^-p)
        rs = [a / b for a in (lo(F2), hi(F2)) for b in (lo(F1), hi(F1))]
        Rl0 = (min(rs) * 2 ** P).__floor__(); Rh0 = -((-max(rs) * 2 ** P).__floor__())
        # folga para fora até as duas checagens booleanas passarem (o arredondamento de B.mul soma ~2 ulps + raios)
        sl = 1
        while not nonnegB(sub(mul(dy(Rl0 - sl), F1), F2)) and sl < 1 << 64: sl *= 2
        sh = 1
        while not nonnegB(sub(F2, mul(dy(Rh0 + sh), F1))) and sh < 1 << 64: sh *= 2
        Rl, Rh = Rl0 - sl, Rh0 + sh
        okRl = nonnegB(sub(mul(dy(Rl), F1), F2)); okRh = nonnegB(sub(F2, mul(dy(Rh), F1)))
        c = (Rl + Rh) // 2; Rb = (c < 0, abs(c), max(Rh - c, c - Rl))
        PB = sub(D2, mul(Rb, D1)); Plo, Phi = lo(PB), hi(PB)
        sign = img["orient"]
        sign_ok = (Plo > 0) if sign > 0 else (Phi < 0)
        # inclinação medida: secante das corridas de ponto
        il, ih = Fr(*h["input_lo"]), Fr(*h["input_hi"])
        ep = {r["ep"]: toB(r["Pball"]) for r in R if r["kind"] == "ep_cross"}
        w = ih - il
        sec = ((lo(ep[1]) - hi(ep[0])) / w, (hi(ep[1]) - lo(ep[0])) / w)      # com os raios das bolas
        secc = (Fr(zval(ep[1]), 2 ** P) - Fr(zval(ep[0]), 2 ** P)) / w           # centros
        sec_in = Plo <= secc <= Phi
        sec_resolved = Plo <= sec[0] and sec[1] <= Phi       # o intervalo inteiro da secante cabe em [P]?
        m, M = Fr(*pc["m"]), Fr(*pc["M"]); mn, Mn, MD = pc["mn"], pc["Mn"], pc["MD"]
        gen_in = Plo <= m and M <= Phi           # [m, M] do gerador (jets, divNat) contido no da bola?
        ball_in_dec = Fr(mn, MD) <= Plo and Phi <= Fr(Mn, MD)   # bola dentro dos literais decimais do Lean
        # folgas
        f1_abs = -hi(F1); f1_rel = f1_abs / abs(Fr(zval(F1), 2 ** P))
        cen = Fr(zval(PB), 2 ** P); sgn_rel = (min(abs(Plo), abs(Phi)) / abs(cen)) if sign_ok else Fr(-1)
        wid = Phi - Plo
        sec_rel = min(secc - Plo, Phi - secc) / wid
        info = dict(leg=n, kappa=kap, j=h["j"], s1=h["s1"])
        upd("F1_rel", f1_rel, info); upd("sign_rel", sgn_rel, info); upd("secant_rel", sec_rel, info)
        prod = imul(prod, (Plo, Phi)); prod_gen = imul(prod_gen, (m, M))
        rec = dict(leg=n, kappa=kap, j=h["j"], s1=h["s1"], s2=h["s2"], F1=[fl(lo(F1)), fl(hi(F1))], F2=[fl(lo(F2)), fl(hi(F2))],
                   F1_neg=f1neg, F1_margin_abs=fl(f1_abs), F1_margin_rel=fl(f1_rel), R=[fl(Fr(Rl, 2 ** P)), fl(Fr(Rh, 2 ** P))],
                   R_checks=okRl and okRh, D1=[fl(lo(D1)), fl(hi(D1))], D2=[fl(lo(D2)), fl(hi(D2))],
                   P=[fl(Plo), fl(Phi)], P_exact=[str(Plo), str(Phi)], P_ratio=fl(Phi / Plo) if Plo * Phi > 0 else None,
                   sign=sign, sign_ok=sign_ok, sign_margin_rel=fl(sgn_rel), secant_centre=fl(secc), secant_ball=[fl(sec[0]), fl(sec[1])], secant_resolved=sec_resolved,
                   R_slack_ulps=[sl, sh], P_lo_minus_gen=fl(Plo - m), P_hi_minus_gen=fl(Phi - M),
                   secant_in=sec_in, secant_margin_rel=fl(sec_rel), gen=[fl(m), fl(M)], gen_in_ball=gen_in,
                   ball_in_lean_literals=ball_in_dec, width_ball_over_gen=fl(wid / (M - m)))
        out["legs"].append(rec)
        print("trecho %d k=%-5d F1 em B [%.4e, %.4e] neg=%s (folga rel %.4f) | R [%.6e, %.6e] ok=%s | [P] = [%.10g, %.10g] "
              "sinal %s %s (folga rel %.4f) | secante %.12g (+-%.1e) dentro=%s (folga rel %.4f) | gerador [%.10g, %.10g] dentro=%s "
              "largura bola/gerador %.6f | dentro dos literais mn/Mn: %s" %
              (n, kap, rec["F1"][0], rec["F1"][1], f1neg, f1_rel, rec["R"][0], rec["R"][1], okRl and okRh, Plo, Phi,
               "+" if sign > 0 else "-", sign_ok, sgn_rel, secc, (sec[1] - sec[0]) / 2, sec_in, sec_rel, m, M, gen_in, rec["width_ball_over_gen"], ball_in_dec))
    allok = all(r["F1_neg"] and r["R_checks"] and r["sign_ok"] and r["secant_in"] for r in out["legs"])
    inside = 0 < prod[0] and prod[1] < 1
    out.update(product=[fl(prod[0]), fl(prod[1])], product_exact=[str(prod[0]), str(prod[1])], product_in_01=inside,
               product_gen=[fl(prod_gen[0]), fl(prod_gen[1])], all_ok=allok,
               worst={k: (fl(v[0]), v[1]) for k, v in worst.items()},
               one_minus_P_slope=[fl(1 - prod[1]), fl(1 - prod[0])])
    print("PRODUTO dos 9 intervalos (bolas): [%.6e, %.6e]  dentro de (0,1): %s   (gerador: [%.6e, %.6e])" %
          (prod[0], prod[1], inside, prod_gen[0], prod_gen[1]))
    print("1 - P' em [%.8f, %.8f]" % (1 - prod[1], 1 - prod[0]))
    for k, v in sorted(worst.items()): print("MENOR FOLGA %-10s %.6f  %s" % (k, v[0], json.dumps(v[1])))
    print("TUDO OK:", allok and inside)
    if len(sys.argv) > 2 and sys.argv[1] == "--json":
        json.dump(out, open(sys.argv[2], "w"), indent=1, sort_keys=True)

if __name__ == "__main__":
    main()
