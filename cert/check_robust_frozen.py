#!/usr/bin/env python3
"""Check that the v1.1.0 target and control modules still have exactly the frozen statements.

Companion of cert/check_sanity_frozen.py, which is unchanged and still checks the three v1.0
sanity modules. The frozen copies are in cert/robust_frozen/ (taken from git at FROZEN_COMMIT),
listed with their SHA-256 in cert/robust_frozen/SHA256SUMS and below.

Two kinds of files:
  * "copy": the target files, fixed before their proofs (definitions only). The current file
    must be byte-identical to the frozen copy.
  * "strip": the control and mutant modules. The current file is stripped with the function
    `strip` of cert/check_sanity_frozen.py itself (loaded from its source, not copied): auxiliary
    declarations whose name is not in the frozen file are removed, and the body of every
    `theorem` is replaced by ` := sorry`. The stripped file must be byte-identical to the frozen
    copy. The frozen copies keep every `def` (private ones too) and every public theorem; the
    private theorems are the auxiliary lemmas.
    One change to the v1.0 method, made outside its code: `strip` takes the body of a theorem
    from the first ` :=` after its name, which would cut a statement that contains `let x :=`
    (`AttractingCircleControl.time_shifted_orbits_count_once`). So the ` :=` of every line that
    starts with `let` is masked before `strip` and restored after it (`strip_robust`). On every
    other theorem the result is the v1.0 one.
Exit code 0 iff all seven are identical.
Usage: python3 cert/check_robust_frozen.py
"""
import ast
import difflib
import hashlib
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FROZEN_COMMIT = "ad21f3d14dce2d66b25f0ad247935203fe582774"  # provenance of the copies only
FROZEN_DIR = os.path.join(ROOT, "cert", "robust_frozen")
FROZEN = {
    "Robust/PerkoLimitCycles.lean":
        ("copy", "9c7398b6b5dbb29b3d128fc5fff586ab03a3932ef20dd0a5ad78c61385edf6f9"),
    "Robust/MeetsLimitCycles.lean":
        ("copy", "a54e659c50f793cabf919f4236ec22b637fa24334478f4e2652dbe8ab0cd75d2"),
    "Sanity/SamePeriodMutation.lean":
        ("strip", "0c6739c42d19bedd45d868a3777be642d5e9c7e6d0daaf850ec3170c9a543c09"),
    "Sanity/OrbitMutationControls.lean":
        ("strip", "59f01e0b613213f2e0acf5d587e1fd5f41b0a06f43277e0784c54b7341689ca7"),
    "Sanity/Mutants/PeriodicOrbit.lean":
        ("strip", "ef3f8dfe39819298eb08e12a46ea127e5b2bc8dce1a8f2a2967d4afaee2f47ec"),
    "Sanity/Mutants/LimitCycle.lean":
        ("strip", "1d8dbf1918b2c5f32b85d73e56e0e20983c340f60e1541eddb89d594aa0e4162"),
    "Sanity/Mutants/Count.lean":
        ("strip", "03f08f2bd1b7563279987f72b08a5095e48be049618b5bad261387a5e4044d90"),
}


def load_v1_method():
    """DECL and strip, taken from cert/check_sanity_frozen.py without running its checks."""
    path = os.path.join(ROOT, "cert", "check_sanity_frozen.py")
    tree = ast.parse(open(path, encoding="utf8").read(), path)
    keep = [node for node in tree.body
            if (isinstance(node, ast.FunctionDef) and node.name == "strip")
            or (isinstance(node, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == "DECL" for t in node.targets))]
    assert len(keep) == 2, "cert/check_sanity_frozen.py: DECL or strip not found"
    ns = {"re": re}
    exec(compile(ast.Module(body=keep, type_ignores=[]), path, "exec"), ns)
    return ns["DECL"], ns["strip"]


MASK = " \x00="
LET_ASSIGN = re.compile(r"^(\s*let\b[^\n]*?) :=", re.M)


def strip_robust(strip, text, names):
    """The v1.0 strip, with the ` :=` of `let` lines masked so that it is not taken as a body."""
    assert MASK not in text
    return strip(LET_ASSIGN.sub(lambda m: m.group(1) + MASK, text), names).replace(MASK, " :=")


def main():
    DECL, strip = load_v1_method()
    ok = True
    for rel, (kind, sha) in FROZEN.items():
        path = "lean/Hilbert16/" + rel
        fpath = os.path.join(FROZEN_DIR, rel)
        frozen = open(fpath, "rb").read()
        fsha = hashlib.sha256(frozen).hexdigest()
        if fsha != sha:
            print("%s: frozen copy %s has SHA-256 %s, not the recorded %s"
                  % (path, os.path.relpath(fpath, ROOT), fsha, sha))
            ok = False
            continue
        ftext = frozen.decode("utf8")
        cur = open(os.path.join(ROOT, path), encoding="utf8").read()
        st = cur if kind == "copy" else strip_robust(strip, cur, set(DECL.findall(ftext)))
        same = st == ftext
        print("%-50s %-5s frozen %s… OK; %s current %s"
              % (path, kind, sha[:8], "stripped" if kind == "strip" else "plain",
                 "IDENTICAL" if same else "DIFFERS"))
        if not same:
            ok = False
            sys.stdout.writelines(difflib.unified_diff(ftext.splitlines(True), st.splitlines(True),
                                                       "frozen/" + path, "current/" + path))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
