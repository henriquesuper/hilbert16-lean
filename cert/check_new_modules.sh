#!/usr/bin/env bash
# Compiles each of the 23 modules added in v1.1.0 with the project options and
# -DwarningAsError=true, one `lake env lean` per module, in dependency order.
#
# The .olean/.ilean files of the new modules go to a temporary directory placed first in
# LEAN_PATH (it links to the published modules' build files), so .lake/build is not written.
# The published modules they import are built first with `lake build` (a no-op when they are
# up to date).
#
# A module passes iff lean exits 0, prints nothing on stderr, and prints on stdout only
# `#print axioms` results and the linter.hashCommand notice that each `#print` triggers.
# Exit status: 0 if all pass, 1 if any fails, 2 on a setup error.
# Usage (from anywhere): bash cert/check_new_modules.sh      (bash 3.2 or later; Mac and Linux)
set -u

ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT/lean" || exit 2

OPTS="-DwarningAsError=true -Dpp.unicode.fun=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3"

# Dependency order (checked below).
MODULES="
Hilbert16.Robust.PrimitivePeriodEquivalence
Hilbert16.Robust.OpenAIDefinitionEquivalence
Hilbert16.Robust.MeetsImpliesContains
Hilbert16.Robust.PerkoLimitCycles
Hilbert16.Robust.MeetsLimitCycles
Hilbert16.Robust.BracketIterates
Hilbert16.Robust.PerkoGlue
Hilbert16.Robust.PerkoComparison
Hilbert16.Robust.PerkoHalfTrajectory
Hilbert16.Robust.PerkoLapBound
Hilbert16.Robust.PerkoLimitSet
Hilbert16.Robust.PerkoCertifiedWitnesses
Hilbert16.Robust.PerkoAssembly
Hilbert16.Robust.PerkoYuZeng
Hilbert16.Robust.MeetsSection
Hilbert16.Robust.MeetsCertified
Hilbert16.Robust.MeetsAssembly
Hilbert16.Robust.MeetsYuZeng
Hilbert16.Sanity.SamePeriodMutation
Hilbert16.Sanity.OrbitMutationControls
Hilbert16.Sanity.Mutants.PeriodicOrbit
Hilbert16.Sanity.Mutants.LimitCycle
Hilbert16.Sanity.Mutants.Count
"

HASH_NOTICE="\`#\`-commands, such as '#print', are not allowed in 'Mathlib' [linter.hashCommand]"

file_of() { echo "$1.lean" | sed 's#\.#/#g; s#/lean$#.lean#'; }
is_new() { case " $(echo $MODULES) " in *" $1 "*) return 0 ;; esac; return 1; }

# --- setup checks --------------------------------------------------------------------------
n=0; seen=" "; old=""
for m in $MODULES; do
  n=$((n + 1)); f=$(file_of "$m")
  [ -f "$f" ] || { echo "SETUP: missing file $f" >&2; exit 2; }
  for i in $(sed -n 's/^import \(Hilbert16[A-Za-z0-9_.]*\).*/\1/p' "$f"); do
    if is_new "$i"; then
      case "$seen" in *" $i "*) ;; *) echo "SETUP: $m imports $i, which comes later in the list" >&2; exit 2 ;; esac
    else
      case " $old " in *" $i "*) ;; *) old="$old $i" ;; esac
    fi
  done
  seen="$seen$m "
done
[ "$n" -eq 23 ] || { echo "SETUP: expected 23 modules, the list has $n" >&2; exit 2; }
for f in $(find Hilbert16/Robust Hilbert16/Sanity/Mutants -name '*.lean' | LC_ALL=C sort); do
  m=$(echo "${f%.lean}" | sed 's#/#.#g')
  is_new "$m" || { echo "SETUP: $f is not in the list" >&2; exit 2; }
done

echo "# check_new_modules.sh: 23 modules; published imports:$old"
echo "# lake build of the published imports"
lake build $old > /dev/null 2>&1 || { echo "SETUP: lake build$old failed" >&2; exit 2; }

OUT=$(mktemp -d "${TMPDIR:-/tmp}/check_new_modules.XXXXXX") || exit 2
trap 'rm -rf "$OUT"' EXIT
# Lean takes the whole Hilbert16 tree from the first LEAN_PATH entry that has it, so OUT mirrors
# the built tree with symbolic links; the links of the 23 new modules are removed, so each new
# module is compiled here, before the modules that import it.
LIB="$ROOT/lean/.lake/build/lib/lean"
(cd "$LIB" && find Hilbert16 -type d) | while read -r d; do mkdir -p "$OUT/$d"; done
(cd "$LIB" && find Hilbert16 -type f) | while read -r p; do ln -s "$LIB/$p" "$OUT/$p"; done
for m in $MODULES; do f=$(file_of "$m"); rm -f "$OUT/${f%.lean}".*; done

# --- compile -------------------------------------------------------------------------------
fail=0; k=0
for m in $MODULES; do
  k=$((k + 1)); f=$(file_of "$m"); o="$OUT/${f%.lean}"
  mkdir -p "$(dirname "$o")"
  t0=$(date +%s)
  lake env bash -c 'LEAN_PATH="$0:$LEAN_PATH" exec lean "$@"' "$OUT" \
    $OPTS -o "$o.olean" -i "$o.ilean" "$f" > "$OUT/stdout" 2> "$OUT/stderr"
  rc=$?; t1=$(date +%s)
  # stdout: axiom lines (possibly wrapped onto indented continuation lines) and notices only
  bad=$(awk -v notice="$HASH_NOTICE" '
    $0 == notice { next }
    /^'\''[^'\'']+'\'' depends on axioms: \[/ { next }
    /^'\''[^'\'']+'\'' does not depend on any axioms$/ { next }
    /^ / { next }
    { print }' "$OUT/stdout")
  nax=$(grep -c "depends on axioms\|does not depend on any axioms" "$OUT/stdout")
  nnot=$(grep -cxF "$HASH_NOTICE" "$OUT/stdout")
  status=OK
  if [ "$rc" -ne 0 ] || [ -s "$OUT/stderr" ] || [ -n "$bad" ]; then status=FAIL; fail=1; fi
  printf '%-4s %2d/23 %-45s rc=%d %4ds  axiom-lines=%d hashCommand-notices=%d\n' \
    "$status" "$k" "$m" "$rc" "$((t1 - t0))" "$nax" "$nnot"
  if [ "$status" = FAIL ]; then
    [ -n "$bad" ] && { echo "  unexpected stdout:"; echo "$bad" | sed 's/^/    /'; }
    [ -s "$OUT/stderr" ] && { echo "  stderr:"; sed 's/^/    /' "$OUT/stderr"; }
  fi
  sed 's/^/    | /' "$OUT/stdout" | grep "depends on axioms\|does not depend\|^    |  " || true
done

if [ "$fail" -eq 0 ]; then echo "# ALL 23 OK"; exit 0; fi
echo "# FAILED"; exit 1
