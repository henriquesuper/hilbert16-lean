#!/usr/bin/env bash
# Compile the toy challenge and the four solutions and export each (M8 negative controls).
# Usage: bash build.sh OUT          (run with bash: $PRIM relies on word splitting)
# Needs `lean` and `leanexport` of the toolchain (v4.37.0-rc1) on PATH. Core only: no Mathlib.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$(mkdir -p "$1" && cd "$1" && pwd)
mkdir -p "$OUT/olean/Challenge" "$OUT/olean/Solution"
cp -R "$HERE/src" "$OUT/"
export LEAN_PATH="$(lean --print-libdir):$OUT/olean"
# Same -D options as the YuZeng challenge (those of lean/lakefile.toml); same PRIM targets.
if command -v sha256sum >/dev/null; then SHA=sha256sum; else SHA="shasum -a 256"; fi
OPTS="-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3"
PRIM="Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
for m in Challenge/Toy Solution/Correct Solution/Sorry Solution/ExtraAxiom Solution/OtherStmt; do
  mod=${m//\//.}
  lean --root="$OUT/src" $OPTS -o "$OUT/olean/$m.olean" "$OUT/src/$m.lean"
  leanexport "$mod" -- toy_thm $PRIM > "$OUT/${mod}.ndjson" 2> "$OUT/${mod}.export.err"
  if grep -q PANIC "$OUT/${mod}.export.err"; then echo "PANIC in export of $mod" >&2; exit 1; fi
  echo "$mod: $(wc -c < "$OUT/${mod}.ndjson" | tr -d ' ') bytes, sha256 $($SHA "$OUT/${mod}.ndjson" | cut -d' ' -f1)"
done
