/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Num.Dyadic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reflected expressions and a sound Boolean checker (milestone M1)

`IExpr` is a small syntax of polynomial expressions with rational constants
and division by natural numbers. It has two semantics:

* `IExpr.evalR env : ℝ` is the real value, with variables taken from `env : List ℝ`;
* `IExpr.evalI p box : FI` is a dyadic interval, with variable boxes from `box`.

`IExpr.evalI_sound` (proved once): if every real variable lies in its box
(`List.Forall₂`), the real value lies in the computed interval.

The Boolean checkers `checkNeg`, `checkPos`, `checkLe`, `checkGe` and `checkIn`
are what the kernel evaluates with `decide +kernel`. Each has a soundness
theorem that turns `= true` into a real inequality valid for **all** points of
the box.
-/

namespace H16Num

/-- Reflected expression syntax. -/
inductive IExpr where
  | var (i : ℕ)
  | int (n : ℤ)
  | rat (n : ℤ) (d : ℕ)
  | add (a b : IExpr)
  | sub (a b : IExpr)
  | neg (a : IExpr)
  | mul (a b : IExpr)
  | pow (a : IExpr) (k : ℕ)
  | divNat (a : IExpr) (d : ℕ)
  deriving Repr

namespace IExpr

/-- Real semantics. -/
noncomputable def evalR (env : List ℝ) : IExpr → ℝ
  | var i => env.getD i 0
  | int n => n
  | rat n d => (n : ℝ) / d
  | add a b => evalR env a + evalR env b
  | sub a b => evalR env a - evalR env b
  | neg a => -evalR env a
  | mul a b => evalR env a * evalR env b
  | pow a k => evalR env a ^ k
  | divNat a d => evalR env a / d

/-- Interval semantics at precision `p` (structural recursion). -/
def evalI (p : ℕ) (box : List FI) : IExpr → FI
  | var i => box.getD i ⟨0, 0⟩
  | int n => FI.ofInt p n
  | rat n d => FI.ofRat p n d
  | add a b => FI.add (evalI p box a) (evalI p box b)
  | sub a b => FI.sub (evalI p box a) (evalI p box b)
  | neg a => FI.neg (evalI p box a)
  | mul a b => FI.mul p (evalI p box a) (evalI p box b)
  | pow a k => FI.npow p (evalI p box a) k
  | divNat a d => FI.divNat (evalI p box a) d

/-- Membership of a list of reals in a list of boxes. -/
abbrev InBoxes (p : ℕ) (box : List FI) (env : List ℝ) : Prop :=
  List.Forall₂ (fun I x => FI.Mem p I x) box env

lemma getD_mem {p : ℕ} {box : List FI} {env : List ℝ} (h : InBoxes p box env) (i : ℕ) :
    FI.Mem p (box.getD i ⟨0, 0⟩) (env.getD i 0) := by
  induction h generalizing i with
  | nil => simp [FI.Mem, val]
  | cons hx _ ih =>
    cases i with
    | zero => simpa using hx
    | succ i => simpa using ih i

/-- **Fundamental theorem of interval evaluation** (proved once). -/
theorem evalI_sound {p : ℕ} {box : List FI} {env : List ℝ} (h : InBoxes p box env) :
    ∀ e : IExpr, FI.Mem p (evalI p box e) (evalR env e)
  | var i => getD_mem h i
  | int n => FI.mem_ofInt n
  | rat n d => FI.mem_ofRat n d
  | add a b => FI.mem_add (evalI_sound h a) (evalI_sound h b)
  | sub a b => FI.mem_sub (evalI_sound h a) (evalI_sound h b)
  | neg a => FI.mem_neg (evalI_sound h a)
  | mul a b => FI.mem_mul (evalI_sound h a) (evalI_sound h b)
  | pow a k => FI.mem_npow (evalI_sound h a) k
  | divNat a d => FI.mem_divNat d (evalI_sound h a)

/-! ### Boolean checkers -/

def checkNeg (p : ℕ) (box : List FI) (e : IExpr) : Bool := (evalI p box e).negB
def checkPos (p : ℕ) (box : List FI) (e : IExpr) : Bool := (evalI p box e).posB
def checkLe (p : ℕ) (box : List FI) (e : IExpr) (m : ℤ) : Bool := (evalI p box e).leB m
def checkGe (p : ℕ) (box : List FI) (e : IExpr) (m : ℤ) : Bool := (evalI p box e).geB m
def checkIn (p : ℕ) (box : List FI) (e : IExpr) (J : FI) : Bool := (evalI p box e).subsetB J

theorem checkNeg_sound {p : ℕ} {box : List FI} {e : IExpr} (hc : checkNeg p box e = true)
    {env : List ℝ} (h : InBoxes p box env) : evalR env e < 0 :=
  FI.neg_of_negB hc (evalI_sound h e)

theorem checkPos_sound {p : ℕ} {box : List FI} {e : IExpr} (hc : checkPos p box e = true)
    {env : List ℝ} (h : InBoxes p box env) : 0 < evalR env e :=
  FI.pos_of_posB hc (evalI_sound h e)

theorem checkLe_sound {p : ℕ} {box : List FI} {e : IExpr} {m : ℤ}
    (hc : checkLe p box e m = true) {env : List ℝ} (h : InBoxes p box env) :
    evalR env e ≤ val p m :=
  FI.le_of_leB hc (evalI_sound h e)

theorem checkGe_sound {p : ℕ} {box : List FI} {e : IExpr} {m : ℤ}
    (hc : checkGe p box e m = true) {env : List ℝ} (h : InBoxes p box env) :
    val p m ≤ evalR env e :=
  FI.ge_of_geB hc (evalI_sound h e)

theorem checkIn_sound {p : ℕ} {box : List FI} {e : IExpr} {J : FI}
    (hc : checkIn p box e J = true) {env : List ℝ} (h : InBoxes p box env) :
    FI.Mem p J (evalR env e) :=
  FI.mem_of_subsetB hc (evalI_sound h e)

def checkLeRat (p : ℕ) (box : List FI) (e : IExpr) (n : ℤ) (d : ℕ) : Bool :=
  (evalI p box e).leRatB p n d
def checkGeRat (p : ℕ) (box : List FI) (e : IExpr) (n : ℤ) (d : ℕ) : Bool :=
  (evalI p box e).geRatB p n d

theorem checkLeRat_sound {p : ℕ} {box : List FI} {e : IExpr} {n : ℤ} {d : ℕ}
    (hc : checkLeRat p box e n d = true) {env : List ℝ} (h : InBoxes p box env) :
    evalR env e ≤ (n : ℝ) / d :=
  FI.le_of_leRatB hc (evalI_sound h e)

theorem checkGeRat_sound {p : ℕ} {box : List FI} {e : IExpr} {n : ℤ} {d : ℕ}
    (hc : checkGeRat p box e n d = true) {env : List ℝ} (h : InBoxes p box env) :
    (n : ℝ) / d ≤ evalR env e :=
  FI.ge_of_geRatB hc (evalI_sound h e)

/-- A conjunction of many checks, evaluated as one `Bool` (for batching
independent certificate obligations into one kernel call). -/
def checkAll (cs : List Bool) : Bool := cs.all id

theorem checkAll_mem {cs : List Bool} (h : checkAll cs = true) {c : Bool} (hc : c ∈ cs) :
    c = true := by
  simpa [checkAll] using List.all_eq_true.mp h c hc

/-! ### Horner form -/

/-- Horner form `c₀ + x (c₁ + x (c₂ + …))`. -/
def horner (x : IExpr) : List IExpr → IExpr
  | [] => int 0
  | c :: cs => add c (mul (horner x cs) x)

theorem evalR_horner (env : List ℝ) (x : IExpr) (cs : List IExpr) :
    evalR env (horner x cs) =
      ∑ i ∈ Finset.range cs.length, evalR env (cs.getD i (int 0)) * evalR env x ^ i := by
  induction cs with
  | nil => simp [horner, evalR]
  | cons c cs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [horner, evalR, ih, List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one,
      pow_succ]
    rw [add_comm, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring

end IExpr

end H16Num
