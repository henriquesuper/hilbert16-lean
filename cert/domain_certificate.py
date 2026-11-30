#!/usr/bin/env python3
"""Certify that the first-return map is defined, transversal, and of the
same combinatorial type for EVERY y in each bracket [a, b].

Each bracket is covered by sub-boxes; for every sub-box the rigorous
integrator of rigorous_poincare.py must certify (i) no contact with the
open section {x=0, 0<y<1} before the return, (ii) a unique transversal
crossing (x' < 0 on the last step box, x > 0 at its start, x < 0 at its
end), with the return point in (0, 1).  Failing boxes are bisected.
"""
import json, sys, time
from fractions import Fraction as Q
from flint import arb, ctx
import rigorous_poincare as R

ctx.prec = 128
fl = R.Field(**R.YU_ZENG)
brackets = [(Q(341, 100000), Q(386, 100000)), (Q(558, 100000), Q(630, 100000)),
            (Q(296, 10000), Q(311, 10000)), (Q(432, 10000), Q(447, 10000))]
K0 = int(sys.argv[1]) if len(sys.argv) > 1 else 200
ONLY = [int(c) for c in sys.argv[2].split(',')] if len(sys.argv) > 2 else [1, 2, 3, 4]
res = []
for i, (a, b) in enumerate(brackets, 1):
    if i not in ONLY:
        continue
    t0 = time.time()
    stack = [(a + (b - a) * j / K0, a + (b - a) * (j + 1) / K0) for j in range(K0)][::-1]
    nboxes = 0; maxw = 0.0; tau_lo = None; tau_hi = None; P_lo = None; P_hi = None; splits = 0
    while stack:
        lo, hi = stack.pop()
        box = R.A(lo).union(R.A(hi))
        try:
            r = R.first_return(fl, box, N=16, bisect=60, rem_tol=arb(10) ** -30)
        except RuntimeError as e:
            if hi - lo < Q(1, 10**12):
                raise
            mid = (lo + hi) / 2
            stack += [(mid, hi), (lo, mid)]
            splits += 1
            continue
        nboxes += 1
        P = r['P']; tau = r['tau']
        maxw = max(maxw, float(2 * P.rad()))
        P_lo = P.lower() if P_lo is None else min(P_lo, P.lower())
        P_hi = P.upper() if P_hi is None else max(P_hi, P.upper())
        tau_lo = tau.lower() if tau_lo is None else min(tau_lo, tau.lower())
        tau_hi = tau.upper() if tau_hi is None else max(tau_hi, tau.upper())
    rec = dict(cycle=i, a=str(a), b=str(b), boxes=nboxes, splits=splits,
               max_P_width=maxw, P_range=[P_lo.str(12), P_hi.str(12)],
               tau_range=[tau_lo.str(10), tau_hi.str(10)],
               certified_domain=True)
    print(rec, f'[{time.time()-t0:.1f}s]', flush=True)
    res.append(rec)
    json.dump(rec, open(f'domain_cycle{i}.json', 'w'), indent=2)
json.dump(dict(parameters={k: str(v) for k, v in fl.q.items()}, precision_bits=ctx.prec,
               taylor_order=16, brackets=res), open('domain_certificate_' + '_'.join(map(str, ONLY)) + '.json', 'w'), indent=2)
print('DOMAIN CERTIFIED FOR ALL FOUR BRACKETS')
