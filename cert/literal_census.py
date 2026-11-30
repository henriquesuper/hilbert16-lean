#!/usr/bin/env python3
"""Literal census of leanexport NDJSON files (format 3.1.0).

Counts the top-level expression records (records with an "ie" index) whose payload is `natVal` or
`strVal`: the two records the exporter emits for literals. Declaration names, binder names, JSON
keys and the decimal text inside `natVal` are not counted as String literals. For the Nat literals
it also counts those above 2^63 - 1 (outside the 63-bit scalar range of a 64-bit Lean runtime),
those equal to 2^63 and those >= 2^64, and gives the largest bit length.
The SHA-256 of each file is computed over the bytes read.
Usage: python3 cert/literal_census.py FILE.ndjson... [--ie N]   (--ie N also prints literal N)
"""
import hashlib
import json
import sys

args = sys.argv[1:]
show = None
if "--ie" in args:
    k = args.index("--ie")
    show = int(args[k + 1])
    del args[k:k + 2]
for path in args:
    h = hashlib.sha256()
    nat = st = above63 = eq63 = above64 = maxbits = 0
    maxie = shown = None
    with open(path, "rb") as f:
        for raw in f:
            h.update(raw)
            if b'"ie"' not in raw or b'Val"' not in raw:  # fast filter; parsed below
                continue
            r = json.loads(raw)
            if "ie" not in r:
                continue
            if "natVal" in r:
                nat += 1
                v = int(r["natVal"])
                above63 += v > 2**63 - 1
                eq63 += v == 2**63
                above64 += v >= 2**64
                if v.bit_length() > maxbits:
                    maxbits, maxie = v.bit_length(), r["ie"]
            elif "strVal" in r:
                st += 1
            if show is not None and r["ie"] == show:
                shown = r
    print("%s\n  sha256 %s\n  natVal %d, strVal %d\n  Nat literals > 2^63-1: %d (== 2^63: %d; >= 2^64: %d)\n"
          "  largest Nat literal: %d bits (ie %s)" % (path, h.hexdigest(), nat, st, above63, eq63, above64, maxbits, maxie))
    if show is not None:
        print("  ie %d: %s" % (show, json.dumps(shown, ensure_ascii=False) if shown else "not a literal record"))
