#!/usr/bin/env python3
"""Import layers of every module of the Hilbert16 library (for the M8 reference build).

Prints one line per layer: `L<k> <module> <module> ...`. Layer k contains the modules all of whose
Hilbert16 imports are in layers < k. All `lean/Hilbert16/**/*.lean` files and the root
`lean/Hilbert16.lean` are included (audits too; the earlier Shi route is not in this release). Mathlib is not included (it comes from
the cache). Options: `--exclude REGEX` (skip matching modules and everything that imports them),
`--summary` (layer sizes only).
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean")


def modules():
    out = {"Hilbert16": os.path.join(LEAN, "Hilbert16.lean")}
    for d, _, fs in os.walk(os.path.join(LEAN, "Hilbert16")):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(d, f)
                rel = os.path.relpath(p, LEAN)[:-5].replace(os.sep, ".")
                out[rel] = p
    return out


def imports(path):
    out = []
    for line in open(path, encoding="utf8"):
        m = re.match(r"\s*import\s+(.+)", line)
        if m:
            out += [x for x in m.group(1).split() if x.startswith("Hilbert16")]
    return out


mods = modules()
deps = {m: imports(p) for m, p in mods.items()}
for m, ds in deps.items():
    for x in ds:
        assert x in mods, "%s imports missing module %s" % (m, x)
excl = None
if "--exclude" in sys.argv:
    excl = re.compile(sys.argv[sys.argv.index("--exclude") + 1])
skip = set()
if excl:
    changed = True
    skip = {m for m in mods if excl.search(m)}
    while changed:
        changed = False
        for m, ds in deps.items():
            if m not in skip and any(x in skip for x in ds):
                skip.add(m); changed = True
todo = {m for m in mods if m not in skip}
done, layers = set(), []
while todo:
    L = sorted(m for m in todo if all(x in done for x in deps[m]))
    assert L, "import cycle among %s" % sorted(todo)[:5]
    layers.append(L)
    done |= set(L)
    todo -= set(L)
if "--summary" in sys.argv:
    print("%d modules in %d layers (%d excluded): %s" % (sum(map(len, layers)), len(layers), len(skip),
          " ".join(str(len(L)) for L in layers)))
else:
    for k, L in enumerate(layers):
        print("L%d %s" % (k, " ".join(L)))
