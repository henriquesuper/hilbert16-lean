#!/usr/bin/env python3
"""Check that the sanity modules still have exactly the frozen statements.

The frozen files are the copies in cert/sanity_frozen/ (taken from git at FROZEN_COMMIT, so the check
does not need the history); their SHA-256 must be the ones recorded in the private decision register
(2026-11-27, 23:05 PST), also listed in cert/sanity_frozen/SHA256SUMS. Each current file is "stripped":
  * `import Hilbert16.Sanity.Aux...` lines are removed;
  * declarations whose name is not in the frozen file (auxiliary lemmas) are removed, with their
    docstring;
  * the body of every `theorem` (from the first ` :=` after its name to the next line that starts in
    column 0) is replaced by ` := sorry`.
The stripped file must be byte-identical to the frozen file. Exit code 0 iff all three are.
Usage: python3 cert/check_sanity_frozen.py
"""
import hashlib
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FROZEN_COMMIT = "27497a858f234154623b86f5775c1c16e3ff1fa8"  # provenance of the copies only
FROZEN_DIR = os.path.join(ROOT, "cert", "sanity_frozen")
FROZEN = {
    "lean/Hilbert16/Sanity/Definitions.lean":
        "fc48b35704e3cd7783fad8a506893efff38c15d23bcf32c2b4ab16fc0f8f47a0",
    "lean/Hilbert16/Sanity/YuZengExplicit.lean":
        "b618a582d1d5affa0a4ff6089477bbcaa504115605ea29f0f13b9fce831a61a1",
    "lean/Hilbert16/Sanity/OneCycle.lean":
        "dd2382b9f1bbad648b9117886a631e10caedf5dc9ebca061f4e194ed69795962",
}
DECL = re.compile(r"^(?:theorem|lemma|def|private theorem|private lemma|private def) (\S+)", re.M)


def strip(text, frozen_names):
    text = re.sub(r"^import Hilbert16\.Sanity\.Aux\S*\n", "", text, flags=re.M)
    lines = text.split("\n")
    out, i, n = [], 0, len(lines)
    while i < n:
        ln = lines[i]
        # a docstring followed by a declaration: keep or drop as a unit
        j = i
        if ln.startswith("/--"):
            while not lines[j].rstrip().endswith("-/"):
                j += 1
            j += 1
        m = DECL.match(lines[j]) if j < n else None
        if m:
            name = m.group(1)
            k = j + 1  # end of the declaration: next column-0 line (blank lines excluded)
            while k < n and (lines[k][:1] in (" ", "") or lines[k].startswith("  ")):
                if lines[k] == "" and k + 1 < n and lines[k + 1][:1] not in (" ", ""):
                    break
                k += 1
            decl = "\n".join(lines[j:k])
            if name not in frozen_names:
                i = k + 1 if k < n and lines[k] == "" else k  # drop the aux lemma and one blank line
                continue
            if decl.startswith("theorem"):
                p = decl.find(" :=")
                assert p >= 0, name
                decl = decl[:p] + " := sorry"
            out += lines[i:j] + decl.split("\n")
            i = k
            continue
        out.append(ln)
        i += 1
    return "\n".join(out)


ok = True
for path, sha in FROZEN.items():
    fpath = os.path.join(FROZEN_DIR, os.path.basename(path))
    frozen = open(fpath, "rb").read()
    fsha = hashlib.sha256(frozen).hexdigest()
    if fsha != sha:
        print("%s: frozen copy %s has SHA-256 %s, not the recorded %s"
              % (path, os.path.relpath(fpath, ROOT), fsha, sha))
        ok = False
        continue
    ftext = frozen.decode("utf8")
    names = set(DECL.findall(ftext))
    cur = open(os.path.join(ROOT, path), encoding="utf8").read()
    st = strip(cur, names)
    same = st == ftext
    print("%-45s frozen %s… OK; stripped current %s" % (path, sha[:8], "IDENTICAL" if same else "DIFFERS"))
    if not same:
        ok = False
        import difflib
        sys.stdout.writelines(difflib.unified_diff(ftext.splitlines(True), st.splitlines(True),
                                                   "frozen/" + path, "stripped/" + path))
sys.exit(0 if ok else 1)
