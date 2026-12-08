#!/usr/bin/env python3
"""Check that no file in the import closure of lean/Hilbert16.lean contains `sorry`.

Two levels:
  1. lexical: every Hilbert16.* module imported (transitively) by the root, with comments and
     string literals removed, must not contain the tokens `sorry`, `admit` or `native_decide`,
     nor any of META: options or code that could switch off or bypass the kernel, or run code
     at elaboration time (`debug.*`, `skipKernelTC`, `elab`, `macro`, `syntax`, `run_cmd`,
     `initialize`, `#eval`, `addDecl`, `Environment`, `implemented_by`, `extern`, `unsafe`,
     `opaque`, `axiom`, `import Lean`, ...); every `set_option` must be in SET_OPTION_OK; and
     lean/lakefile.toml must pass extra arguments to nothing and set only LEAN_OPTIONS_OK;
  2. logical: `lake env lean cert/check_no_sorry.lean` walks every constant of those modules in
     the elaborated environment and reports any whose type or value uses `sorryAx` or
     `Lean.ofReduceBool` (native_decide). Pass --lean to run it too.

With --tests, the modules under lean/Hilbert16/Tests/ (not imported by the root) are added to
both levels: a `sorry` in a negative test would hide the failure it is meant to show. Without
--tests they are listed outside the scope (category "negative tests"), and a forbidden token in
one is still an error, as is any META token (the same rule as with --tests); they are not
imported by the logical check, which then needs only the root build.

Every other module under lean/Hilbert16/ is listed as "outside the scope", with its category
(table OUTSIDE below), and scanned lexically for information. A module outside the scope that
matches no category is an error, so a committed module can never be skipped silently.

Exit code 0 iff both checks pass and every module outside the scope is classified.
With --list, every META and `set_option` occurrence under lean/ (outside .lake, in scope or not)
is printed as file:line, for the record.

Usage: python3 cert/check_no_sorry.py [--lean] [--tests] [--list]
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean")
BAD = re.compile(r"(?<![\w.'])(sorry|admit|native_decide)(?![\w'])")
# Kernel switches and metaprogramming (list of an internal review, extended).
META = re.compile(r"(debug\.[\w.]+"
                  # keywords and attributes (not as a field or namespace component)
                  r"|(?<![\w.'])(?:elab|elab_rules|macro|macro_rules|syntax|run_cmd|run_elab|"
                  r"run_meta|initialize|builtin_initialize|implemented_by|extern|unsafe|opaque|"
                  r"axiom)(?![\w'])"
                  # identifiers, qualified or not (Lean.addDecl, Lean.Environment, ...)
                  r"|(?<![\w'])(?:skipKernelTC|addDecl|Environment|ofReduceBool|trustCompiler)(?![\w'])"
                  r"|#eval\b|^\s*import\s+Lean\b)", re.M)
SET_OPTION = re.compile(r"\bset_option\s+([\w.]+)")
SET_OPTION_OK = re.compile(r"^(linter\.[\w.]+|maxRecDepth)$")  # elaborator/linter only
LEAN_OPTIONS_OK = {"pp.unicode.fun", "autoImplicit", "relaxedAutoImplicit",
                   "weak.linter.mathlibStandardSet", "maxSynthPendingDepth"}
# extra-argument fields, an inline leanOptions table, or a leanOptions section other than the
# package's own [leanOptions] (e.g. [lean_lib.leanOptions]): each is a failure
LAKE_ARGS = re.compile(r"^\s*(moreLeanArgs|weakLeanArgs|moreServerArgs|moreServerOptions|"
                       r"moreLeancArgs|weakLeancArgs|moreLinkArgs|weakLinkArgs|leanOptions)\s*="
                       r"|^\s*(\[+[^\]]*\.leanOptions\]+)", re.M)


def meta_hits(code):
    """(line, token) for each META token and each set_option outside SET_OPTION_OK."""
    out = []
    for k, line in enumerate(code.split("\n"), 1):
        out += [(k, t.strip()) for t in META.findall(line)]
        out += [(k, "set_option " + o) for o in SET_OPTION.findall(line) if not SET_OPTION_OK.match(o)]
    return out


def path_of(mod):
    return os.path.join(LEAN, *mod.split(".")) + ".lean"


def imports(mod):
    out = []
    for line in open(path_of(mod), encoding="utf8"):
        m = re.match(r"\s*import\s+(.+)", line)
        if m:
            out += [x for x in m.group(1).split() if x.startswith("Hilbert16")]
    return out


def strip(text):
    """Remove nested block comments, line comments and string literals (newlines kept, so that
    line numbers stay those of the file)."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and text.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1; continue
        if text.startswith("--", i):
            j = text.find("\n", i); i = n if j < 0 else j; continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                out.extend("\n" * (text[j] == "\n"))
                j += 2 if text[j] == "\\" else 1
            i = j + 1; continue
        out.append(text[i]); i += 1
    return "".join(out)


TESTS = []
if "--tests" in sys.argv:
    td = os.path.join(LEAN, "Hilbert16", "Tests")
    TESTS = sorted("Hilbert16.Tests." + f[:-5] for f in os.listdir(td) if f.endswith(".lean"))
seen, todo = set(), ["Hilbert16"] + TESTS
while todo:
    m = todo.pop()
    if m in seen:
        continue
    seen.add(m)
    todo += imports(m)
hits, mhits = [], []
for m in sorted(seen):
    code = strip(open(path_of(m), encoding="utf8").read())
    for k, line in enumerate(code.split("\n"), 1):
        for t in BAD.findall(line):
            hits.append((m, t))
    mhits += [(m, k, t) for k, t in meta_hits(code)]
print("lexical: %d modules in the root import closure%s, %d forbidden tokens"
      % (len(seen), " (with %d test modules)" % len(TESTS) if TESTS else "", len(hits)))
for m, t in hits:
    print("   ", m, t)
print("meta: %d kernel-switch / metaprogramming tokens or unlisted set_option in those modules"
      % len(mhits))
for m, k, t in mhits:
    print("    %s:%d %s" % (path_of(m), k, t))
lake = open(os.path.join(LEAN, "lakefile.toml"), encoding="utf8").read()
sec = re.search(r"^\[leanOptions\]\n(.*?)(?=^\[)", lake, re.S | re.M)
opts = set(re.findall(r"^([\w.]+)\s*=", sec.group(1), re.M)) if sec else set()
largs = ["".join(g) for g in LAKE_ARGS.findall(lake)]
print("lakefile: leanOptions %s; extra-argument fields: %s"
      % (", ".join(sorted(opts)) or "none", ", ".join(largs) or "none"))
for o in sorted(opts - LEAN_OPTIONS_OK):
    print("    UNLISTED leanOption", o)
ok = not hits and not mhits and not largs and opts <= LEAN_OPTIONS_OK

# Modules under lean/Hilbert16/ outside the scope above: each must match a category.
OUTSIDE = [
    (r"^Hilbert16\.AxiomAudit", "audit script (#print axioms only)", ()),
    # Only reached without --tests (with it they are in the scope above). No token allowed.
    (r"^Hilbert16\.Tests\.", "negative tests, not imported by the root (in scope with --tests)", ()),
    # Statements frozen, proofs pending: `sorry` expected until each module is proved; then drop
    # it from this tuple. A Sanity module not in the tuple counts as proved: any forbidden or meta
    # token in it is an error, and --lean adds it to the logical check (as --tests does).
    (r"^Hilbert16\.Sanity\.", "definition sanity theorems, not imported by the root",
     ()),
    # v1.1.0: imported by the second root Hilbert16Robust, not by Hilbert16. Proved, checked like
    # the Sanity modules: any forbidden or meta token is an error, and --lean adds them.
    (r"^Hilbert16\.Robust\.",
     "v1.1.0 modules, not imported by the root (imported by Hilbert16Robust)", ()),
]
PROVED_PAT = r"^Hilbert16\.(Sanity|Robust)\."
allmods = set()
for d, _, fs in os.walk(os.path.join(LEAN, "Hilbert16")):
    for f in fs:
        if f.endswith(".lean"):
            allmods.add(os.path.relpath(os.path.join(d, f), LEAN)[:-5].replace(os.sep, "."))
outside = sorted(allmods - seen)
PROVED = []  # outside the root, claimed as proved: checked like the root closure
print("outside the scope: %d modules" % len(outside))
for m in outside:
    cat = next(((c, exp) for pat, c, exp in OUTSIDE if re.search(pat, m)), None)
    code = strip(open(path_of(m), encoding="utf8").read())
    toks = sorted(set(BAD.findall(code)))
    toks += sorted(set(t for _, t in meta_hits(code)))  # informative only
    if cat is None:
        print("    UNCLASSIFIED", m, toks or "")
        ok = False
    else:
        proved = re.search(PROVED_PAT, m) is not None and m not in cat[1]
        if proved:
            PROVED.append(m)
        note = (" (expected)" if m in cat[1] else " (NOT EXPECTED)") if toks else ""
        # a forbidden token where none is expected is an error; so is any token in a proved module
        # or in a negative test (strict as with --tests)
        strict = proved or m.startswith("Hilbert16.Tests.")
        if toks and m not in cat[1] and (strict or BAD.search(code)):
            note += ": ERROR"
            ok = False
        print("    %-45s %s%s%s" % (m, cat[0], "; proved" if proved else "",
                                    ("; tokens " + ", ".join(toks) + note) if toks else ""))
if PROVED:
    print("proved outside the root (lexical check above, logical check with --lean): %s"
          % ", ".join(PROVED))
if "--list" in sys.argv:
    print("all META / set_option occurrences under lean/ (outside .lake):")
    files = []
    for d, ds, fs in os.walk(LEAN):  # prune .lake while walking (do not sort the walk itself)
        ds[:] = [x for x in ds if x != ".lake"]
        files += [os.path.join(d, f) for f in fs if f.endswith(".lean")]
    for p in sorted(files):
        code = strip(open(p, encoding="utf8").read())
        for k, line in enumerate(code.split("\n"), 1):
            for t in META.findall(line) + ["set_option " + o for o in SET_OPTION.findall(line)]:
                print("    %s:%d %s" % (os.path.relpath(p, os.path.dirname(LEAN)), k, t.strip()))
if "--lean" in sys.argv:
    src = os.path.join(ROOT, "cert", "check_no_sorry.lean")
    extra = TESTS + PROVED
    if extra:  # same check, with the test modules and the proved outside modules imported as well
        body = open(src, encoding="utf8").read()
        assert body.startswith("import Hilbert16\n")
        tmp = os.path.join(LEAN, ".lake", "check_no_sorry_tests.lean")
        with open(tmp, "w", encoding="utf8") as f:
            f.write("".join("import %s\n" % t for t in extra) + body)
        src = tmp
    r = subprocess.run(["lake", "env", "lean", src], cwd=LEAN, capture_output=True, text=True)
    print(r.stdout.strip() or r.stderr.strip())
    ok = ok and r.returncode == 0 and "NO-SORRY OK" in r.stdout
sys.exit(0 if ok else 1)
