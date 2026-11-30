import Hilbert16

/-! Logical no-`sorry` check (run with `lake env lean cert/check_no_sorry.lean` from `lean/`).

Every constant declared in a `Hilbert16.*` module of the root import closure is inspected: its
type and value may use no axiom other than `propext`, `Classical.choice` and `Quot.sound`. This
catches `sorry` (`sorryAx`), `native_decide` (which in this Lean version adds an auxiliary axiom
`…native_decide.ax_…` per use) and any `axiom` declared in the project. Prints `NO-SORRY OK` and
the counts, or the offending constants with the axioms they use. -/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := env.header.moduleNames
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut nmods : Nat := 0
  let mut nconst : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for i in [:names.size] do
    let m := names[i]!
    if (`Hilbert16).isPrefixOf m then
      nmods := nmods + 1
      for c in env.header.moduleData[i]!.constNames do
        nconst := nconst + 1
        if let some ci := env.find? c then
          if ci matches .axiomInfo _ then bad := bad.push (c, c)
          -- `value?` omits theorem values of imported modules, so read them directly
          let exprs : Array Expr := match ci with
            | .thmInfo v => #[v.type, v.value]
            | .defnInfo v => #[v.type, v.value]
            | .opaqueInfo v => #[v.type, v.value]
            | _ => #[ci.type]
          let used := exprs.foldl (fun acc e => acc ++ e.getUsedConstants) #[]
          for u in used do
            if let some (.axiomInfo _) := env.find? u then
              if !std.contains u then bad := bad.push (c, u)
  if bad.isEmpty then
    logInfo m!"NO-SORRY OK: {nmods} Hilbert16 modules, {nconst} constants, only propext / Classical.choice / Quot.sound used directly"
  else
    logError m!"non-standard axioms used directly by {bad.size} (constant, axiom) pairs: {bad.toList.take 20}"
