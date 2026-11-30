#!/usr/bin/env python3
"""Whole-bracket certificates for the four Yu-Zeng brackets.

For each bracket [a, b] the interval is cut into rational boxes (adaptively
bisected on failure); for every box the rigorous Lohner computation
certifies that the first return to {x=0, 0<y<1} is defined, the final
crossing is transversal (x' < 0), P(box) is inside (0, 1), and

  * brackets 1-3 (method "variational", original time, 4-D Lohner with
    the variational equation): an enclosure of P'(y) - 1 of constant sign;
  * bracket 4 (method "rescaled-chain", 8 intermediate sections, time
    rescaled by 1/(1+x^2+y^2)): an enclosure of the integral of div F along
    the orbit, of constant (negative) sign, so P'(y*) = exp(int div) < 1 at
    every fixed point y* in the bracket.
"""
from __future__ import annotations

import json
import sys
import time
from fractions import Fraction as Q
from multiprocessing import Pool

import lohner
import lohner_rs

BRACKETS = {
    1: (Q(341, 100000), Q(193, 50000), Q(1, 500000), "variational"),
    2: (Q(279, 50000), Q(63, 10000), Q(1, 500000), "variational"),
    3: (Q(37, 1250), Q(311, 10000), Q(1, 100000), "variational"),
    4: (Q(27, 625), Q(447, 10000), Q(1, 250000), "rescaled-chain"),
}


def work(args):
    lo, hi, method = args
    if method == "variational":
        r = lohner.run_box((lo, hi, 128, 16, True))
        good = r.get("ok") and r.get("dPm1_sign") in "+-"
    else:
        r = lohner_rs.chain_box((lo, hi, 128, 16))
        good = r.get("ok") and r.get("divint_sign") in "+-"
    r["good"] = bool(good)
    return (lo, hi, r)


def main(k):
    a, b, w, method = BRACKETS[k]
    n = int((b - a) / w) + (1 if (b - a) % w else 0)
    boxes = [(a + i * (b - a) / n, a + (i + 1) * (b - a) / n, method) for i in range(n)]
    done = []
    t0 = time.time()
    depth = 0
    with Pool(8) as pool:
        while boxes and depth <= 6:
            nxt = []
            for lo, hi, r in pool.imap_unordered(work, boxes):
                if r["good"]:
                    done.append((lo, hi, r))
                else:
                    m = (lo + hi) / 2
                    nxt += [(lo, m, method), (m, hi, method)]
            print(f"cycle {k} depth {depth}: {len(boxes)} boxes, {len(nxt)//2} failed, "
                  f"{time.time()-t0:.0f}s", flush=True)
            boxes, depth = nxt, depth + 1
    done.sort(key=lambda x: x[0])
    cover = all(done[i][1] == done[i + 1][0] for i in range(len(done) - 1)) and \
        done[0][0] == a and done[-1][1] == b and not boxes
    key = "dPm1_sign" if method == "variational" else "divint_sign"
    signs = sorted({d[2][key] for d in done})
    out = dict(cycle=k, bracket=[str(a), str(b)], method=method, n_boxes=len(done),
               covers_bracket=cover, all_boxes_certified=all(d[2]["good"] for d in done),
               sign=signs, seconds=round(time.time() - t0), boxes=[d[2] for d in done])
    if method == "variational":
        out["P_prime_minus_1_min"] = min(float(d[2]["dPm1_lo"].split()[0].strip("[")) for d in done)
        out["P_prime_minus_1_max"] = max(float(d[2]["dPm1_hi"].split()[0].strip("[")) for d in done)
    else:
        out["div_integral_min"] = min(float(d[2]["divint_lo"].split()[0].strip("[")) for d in done)
        out["div_integral_max"] = max(float(d[2]["divint_hi"].split()[0].strip("[")) for d in done)
    out["P_range"] = [min(d[2]["P_lo"] for d in done), max(d[2]["P_hi"] for d in done)]
    out["CERTIFIED"] = bool(cover and out["all_boxes_certified"] and len(signs) == 1)
    with open(f"domain_cycle{k}.json" if k in (3, 4) else f"domain_deriv_cycle{k}.json", "w") as f:
        json.dump(out, f, indent=1)
    print({x: out[x] for x in out if x != "boxes"}, flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]))
