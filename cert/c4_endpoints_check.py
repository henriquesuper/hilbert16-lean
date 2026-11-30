#!/usr/bin/env python3
"""Ciclo 4: pré-checagem das pontas dos trechos 1 e 9 (não confiável; stdlib + geradores do repositório; determinística).

Lê cert/m6_c4_leg{1,9}.jsonl (gen_m6_c4.py emit) e, para as três corridas C0 de cada trecho (caixa inteira
"box" e as duas corridas de ponto "ep0"/"ep1"), checa passo a passo, em coordenadas ORIGINAIS:

 1. legWinOK(E):  x_hi < 0 ou x_lo > 0 ou y_lo >= 1 ou y_hi <= 0   (E não toca W = {0} x (0,1));
 2. StepCert.avoidB (Crossing.lean) avaliado com o campo ORIGINAL escalado yzQB/kappa sobre o certificado de passo
    levado de volta (E, hull X0, hull X1 com a permutação com sinal desfeita); dxE = jets de ordem N+1, índice 1,
    exatamente como em Crossing.lean.  Dá OffW = (x = 0 -> y <= 0) em (0, h], que implica "fora de W";
 3. trecho 1: primeiro passo a partir do qual legWinOK vale até o fim; sinal de x' em E nos passos anteriores;
 4. trecho 9 (u = (x, y), conjugação identidade): emulação do ACross.check (AffStep.lean) no passo de cruzamento:
    r <= c, (c + r)*hd <= hn*2^p, dxE < 0 em E, x(T1) > 0, x(T2) < 0, y(Tb) dentro de (a, b) = colchete do ciclo 4.
Uso: c4_endpoints_check.py [--json SAIDA]
"""
import json, os, sys
from fractions import Fraction as Fr
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
import gen_m6_c4 as C                      # Leg (QF conjugado/escalado), jets, P; não escreve nada ao importar
import gen_m4_bracket as A, gen_m3_return as G
P = C.P; BR = C.BRACKET
def tb(j): return (bool(j[0]), j[1], j[2])
def taf(X): return ((tb(X[0][0]), tb(X[0][1])), (tb(X[1][0]), tb(X[1][1])))
def lo(b): return Fr(C.zval(b) - b[2], 2 ** P)
def hi(b): return Fr(C.zval(b) + b[2], 2 ** P)
def back(L, ub): return tuple(L.zballs(ub))          # bolas u -> (x, y), exato
def F(q): return float(q)

def orig_leg(kap):
    """Campo ORIGINAL escalado (u = (x, y)): é o QF do trecho 9 (j = 0, s1 = s2 = +1)."""
    L = C.Leg(8); assert (L.j, L.s1, L.s2) == (0, 1, 1) and L.kap == kap; return L

def runs(R):
    out = {}
    for r in R:
        k = r["kind"]; run = "box" if k.startswith("box") else ("ep%s" % r["ep"] if k.startswith("ep") else None)
        if run is None: continue
        out.setdefault(run, dict(start=None, steps=[], cross=None))
        if k.endswith("_start"): out[run]["start"] = taf(r["X0"])
        elif k.endswith("_step"): out[run]["steps"].append(r)
        elif k.endswith("_cross"): out[run]["cross"] = r
    return out

def check_leg(n, t0):
    R = [json.loads(l) for l in open(os.path.join(D, "m6_c4_leg%d.jsonl" % n))]
    h = R[0]; L = C.Leg(n - 1); kap = h["kappa"]; assert L.kap == kap
    Lo = orig_leg(kap); res = dict(leg=n, kappa=kap, j=h["j"], s1=h["s1"], s2=h["s2"], runs={})
    for nm, ru in sorted(runs(R).items()):
        X = ru["start"]; t = Fr(0); rows = []
        allst = ru["steps"] + [ru["cross"]]
        for k, s in enumerate(allst):
            E = (tb(s["E"][0]), tb(s["E"][1])); X1 = taf(s["X1"])
            Eo = back(L, E); X0o = back(L, A.hull2(X)); X1o = back(L, A.hull2(X1))
            dt = Fr(s["hn"], s["hd"] * kap)
            win = hi(Eo[0]) < 0 or lo(Eo[0]) > 0 or lo(Eo[1]) >= 1 or hi(Eo[1]) <= 0
            # StepCert.avoidB no campo original escalado, sobre o certificado levado de volta
            Fx = G.dxE(P, Lo.Q, dict(E=Eo, N=s["N"]))
            cl = None
            for c_, ok in (("Ey<0", G.negB(Eo[1])), ("Ex>0", G.posB(Eo[0])), ("Ex<0", G.negB(Eo[0])),
                           ("x-dec", G.negB(Fx) and (G.nonposB(X0o[0]) or G.posB(X1o[0]))),
                           ("x-inc", G.posB(Fx) and (G.nonnegB(X0o[0]) or G.negB(X1o[0])))):
                if ok: cl = c_; break
            rows.append(dict(step=k, cross=(s is ru["cross"]), t0=t0 + t, t1=t0 + t + dt, x=(lo(Eo[0]), hi(Eo[0])),
                             y=(lo(Eo[1]), hi(Eo[1])), win=win, avoid=cl, dx=(lo(Fx), hi(Fx)),
                             X0x=(lo(X0o[0]), hi(X0o[0])), X1x=(lo(X1o[0]), hi(X1o[0])), gen=s.get("avoid_orig")))
            X = X1; t += dt
        cr = ru["cross"]
        res["runs"][nm] = dict(rows=rows, T=t, cross=cr)
    return res, L, Lo

def leg9_cross(L, ru_start_X, steps, cr, t0):
    """ACross.check emulado (AffStep.lean) com QB = QB do trecho 9 (= yzQB/32 em coordenadas originais)."""
    X = ru_start_X
    for s in steps: X = taf(s["X1"])
    E = (tb(cr["E"][0]), tb(cr["E"][1])); N = cr["N"]; c, r, hn, hd = cr["c"], cr["r"], cr["hn"], cr["hd"]
    st = A.astep(L.Q, N, hn, hd, X)                  # refaz o passo (mesmo E e X1 que o gerador gravou?)
    same = (st["E"] == E) and (st["X1"] == taf(cr["X1"]))
    o1 = A.aout(L.Q, N, X, E, (False, c - r, 0)); o2 = A.aout(L.Q, N, X, E, (False, c + r, 0))
    ob = A.aout(L.Q, N, X, E, (False, c, r)); yb = A.hull(ob[1])
    dx = G.dxE(P, L.Q, dict(E=E, N=N))
    Tpre = sum(Fr(s["hn"], s["hd"]) for s in steps)
    ok = dict(r_le_c=r <= c, hd_pos=hd > 0, t2_in_step=(c + r) * hd <= hn * 2 ** P, dxE_neg=G.negB(dx),
              x_T1_pos=G.posB(A.hull(o1[0])), x_T2_neg=G.negB(A.hull(o2[0])),
              y_in_bracket=BR[0] < lo(yb) and hi(yb) < BR[1], step_reproduced=same)
    t1 = t0 + (Tpre + Fr(c - r, 2 ** P)) / L.kap; t2 = t0 + (Tpre + Fr(c + r, 2 ** P)) / L.kap
    return ok, dict(t1=t1, t2=t2, ylo=lo(yb), yhi=hi(yb), dx=(lo(dx), hi(dx)), Tcross_step=Fr(hn, hd * L.kap))

def main():
    out = {}
    # tempo global (tempo F) do início de cada trecho: soma dos tempos de cadeia da corrida "box" dos anteriores
    T0 = {}; acc = Fr(0)
    for n in range(1, 10):
        R = [json.loads(l) for l in open(os.path.join(D, "m6_c4_leg%d.jsonl" % n))]
        kap = R[0]["kappa"]; T0[n] = acc
        acc += sum(Fr(r["hn"], r["hd"] * kap) for r in R if r["kind"] in ("box_step", "box_cross"))
    # ---- trecho 1
    r1, L1, _ = check_leg(1, T0[1]); o1 = {}
    for nm, ru in sorted(r1["runs"].items()):
        rows = ru["rows"]; bad = [w for w in rows if not w["win"]]
        first = max([w["step"] for w in bad], default=-1) + 1        # legWinOK vale de 'first' até o fim
        noav = [w for w in rows if w["avoid"] is None and not w["win"]]
        exitrows = [dict(step=w["step"], t=[F(w["t0"]), F(w["t1"])], x=[F(w["x"][0]), F(w["x"][1])],
                         y=[F(w["y"][0]), F(w["y"][1])], dx=[F(w["dx"][0]), F(w["dx"][1])],
                         X0x=[F(w["X0x"][0]), F(w["X0x"][1])], X1x=[F(w["X1x"][0]), F(w["X1x"][1])],
                         avoid=w["avoid"], gen=w["gen"]) for w in rows[:first + 1]]
        # a partir de 'first': x_hi < 0 (cláusula Ex<0) em todo passo antes do cruzamento?
        xneg_after = all(w["x"][1] < 0 for w in rows[first:])
        # x' < 0 em E nos passos que tocam W e x(0) = 0: saída monótona
        mono = all(w["dx"][1] < 0 for w in rows[:first])
        o1[nm] = dict(steps=len(rows), win_fail_steps=[w["step"] for w in bad], legWinOK_from_step=first,
                      legWinOK_from_t=F(rows[first]["t0"]) if first < len(rows) else None,
                      t_exit_bound=F(rows[first - 1]["t1"]) if first > 0 else 0.0,
                      no_clause=[w["step"] for w in noav], dx_neg_on_touching=mono, x_neg_after=xneg_after,
                      max_x_hi_after=F(max(w["x"][1] for w in rows[first:])), x_start=rows[0]["X0x"],
                      exit=exitrows)
        print("trecho 1 %-4s passos %3d | tocam W: %s | legWinOK a partir do passo %d (t >= %.6e) | "
              "x' < 0 nesses passos: %s | sem cláusula: %s | x_hi < 0 depois: %s (max x_hi %.3e)" %
              (nm, len(rows), o1[nm]["win_fail_steps"], first, o1[nm]["legWinOK_from_t"], mono, noav and [w["step"] for w in noav],
               xneg_after, o1[nm]["max_x_hi_after"]))
        for e in exitrows:
            print("   passo %d t=[%.3e, %.3e] x=[%.3e, %.3e] y=[%.6f, %.6f] x'=[%.4e, %.4e] X0.x=[%.2e, %.2e] cláusula %s (gerador %s)" %
                  (e["step"], e["t"][0], e["t"][1], e["x"][0], e["x"][1], e["y"][0], e["y"][1], e["dx"][0], e["dx"][1],
                   e["X0x"][0], e["X0x"][1], e["avoid"], e["gen"]))
    o1["x_start_exact_zero"] = all(r1["runs"][k]["rows"][0]["X0x"] == (0, 0) for k in r1["runs"])
    out["leg1"] = o1
    # ---- trecho 9
    r9, L9, _ = check_leg(9, T0[9]); o9 = {}
    R9 = [json.loads(l) for l in open(os.path.join(D, "m6_c4_leg9.jsonl"))]; ru9 = runs(R9)
    assert (L9.j, L9.s1, L9.s2) == (0, 1, 1), "trecho 9 deveria ser identidade"
    for nm, ru in sorted(r9["runs"].items()):
        rows = ru["rows"]; pre = rows[:-1]
        bad = [w["step"] for w in pre if not w["win"]]
        noav = [w["step"] for w in pre if w["avoid"] is None]
        ok, cx = leg9_cross(L9, ru9[nm]["start"], ru9[nm]["steps"], ru9[nm]["cross"], T0[9])
        last = rows[-1]
        o9[nm] = dict(steps=len(rows), pre_win_fail=bad, pre_no_offW_clause=noav,
                      pre_clauses=sorted(set(w["avoid"] for w in pre)),
                      cross_box=dict(x=[F(last["x"][0]), F(last["x"][1])], y=[F(last["y"][0]), F(last["y"][1])],
                                     t=[F(last["t0"]), F(last["t1"])], win=last["win"]),
                      acheck=ok, all_ok=all(ok.values()), t_cross=[F(cx["t1"]), F(cx["t2"])],
                      y_cross=[F(cx["ylo"]), F(cx["yhi"])], y_cross_exact=[str(cx["ylo"]), str(cx["yhi"])],
                      margin_a=F(cx["ylo"] - BR[0]), margin_b=F(BR[1] - cx["yhi"]), dx_cross=[F(cx["dx"][0]), F(cx["dx"][1])],
                      min_ylo_pre=F(min(w["y"][0] for w in pre)),
                      min_xlo_pre=F(min(w["x"][0] for w in pre)))
        print("trecho 9 %-4s passos %3d | antes do cruzamento: legWinOK falha em %s, sem cláusula OffW em %s, cláusulas %s | "
              "ACross %s (%s) | tau em (%.9f, %.9f) | y(tau) em [%.10f, %.10f] | folgas a: %.3e b: %.3e | x' no cruz. [%.4e, %.4e]" %
              (nm, len(rows), bad, noav, o9[nm]["pre_clauses"], o9[nm]["all_ok"], ",".join(k for k, v in ok.items() if not v) or "tudo ok",
               cx["t1"], cx["t2"], cx["ylo"], cx["yhi"], o9[nm]["margin_a"], o9[nm]["margin_b"], cx["dx"][0], cx["dx"][1]))
    out["leg9"] = o9; out["T0"] = {k: F(v) for k, v in T0.items()}; out["T_total"] = F(acc)
    out["bracket"] = [str(BR[0]), str(BR[1])]
    if len(sys.argv) > 2 and sys.argv[1] == "--json":
        json.dump(out, open(sys.argv[2], "w"), indent=1, sort_keys=True, default=str)

if __name__ == "__main__":
    main()
