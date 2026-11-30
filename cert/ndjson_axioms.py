#!/usr/bin/env python3
"""List the axioms declared in a lean4export NDJSON file (format 3.1.0), independently of Lean.

An export made with `leanexport <Module> -- <name>` contains only the closure of <name>, so every
axiom it declares is one that closure depends on. Prints the export metadata, the full SHA-256 of
the file, the number of declarations of each kind, and the axioms.

Exit status (also used by cert/m8_run_checkers.sh):
  0  every axiom is in --allow (or no --allow given)
  1  an axiom outside --allow is declared (printed as NOT PERMITTED)
  3  error: unreadable or malformed file, missing metadata, unknown format version or an unknown
     declaration kind (so a format change cannot hide an axiom)
Usage: python3 cert/ndjson_axioms.py FILE.ndjson [--allow propext,Classical.choice,Quot.sound]
"""
import collections
import hashlib
import json
import sys

DECL_KINDS = ("axiom", "def", "thm", "opaque", "quot", "inductive")
FORMATS = ("3.1.0",)


def fail(msg):
    print("ERROR:", msg)
    sys.exit(3)


def main():
    if len(sys.argv) < 2 or sys.argv[1].startswith("-"):
        fail("usage: ndjson_axioms.py FILE.ndjson [--allow A,B,C]")
    path = sys.argv[1]
    allow = None
    if "--allow" in sys.argv:
        i = sys.argv.index("--allow")
        if i + 1 >= len(sys.argv):
            fail("--allow needs a comma-separated list")
        allow = set(sys.argv[i + 1].split(","))
    names = {0: None}
    kinds = collections.Counter()
    axioms = []
    meta = None
    h = hashlib.sha256()
    try:
        with open(path, "rb") as f:
            for n, raw in enumerate(f, 1):
                h.update(raw)
                if not raw.strip():
                    continue
                o = json.loads(raw)
                if "meta" in o:
                    meta = o["meta"]
                elif "in" in o:
                    if "str" in o:
                        p = names[o["str"]["pre"]]
                        names[o["in"]] = (p + "." if p else "") + o["str"]["str"]
                    elif "num" in o:
                        p = names[o["num"]["pre"]]
                        names[o["in"]] = (p + "." if p else "") + str(o["num"]["i"])
                    else:
                        fail(f"line {n}: unknown name entry {list(o)}")
                elif "ie" in o or "il" in o:
                    continue
                else:
                    ks = [k for k in DECL_KINDS if k in o]
                    if len(ks) != 1:
                        fail(f"line {n}: unknown declaration kind {list(o)}")
                    k = ks[0]
                    kinds[k] += 1
                    if k == "axiom":
                        axioms.append(names[o[k]["name"]])
    except (OSError, ValueError, KeyError, TypeError) as e:
        fail(f"{type(e).__name__}: {e}")
    print("sha256:", h.hexdigest())
    print("meta:", json.dumps(meta))
    if meta is None:
        fail("no meta line (not a lean4export file?)")
    fmt = (meta.get("format") or {}).get("version")
    if fmt not in FORMATS:
        fail(f"format version {fmt!r} not in {FORMATS}")
    if not kinds:
        fail("no declarations")
    print("declarations:", dict(kinds))
    print("axioms:", ", ".join(sorted(axioms)) or "(none)")
    bad = sorted(a for a in axioms if allow is not None and a not in allow)
    if bad:
        print("NOT PERMITTED:", ", ".join(bad))
    sys.exit(1 if bad else 0)


main()
