/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Num.Expr
import Hilbert16.Num.Ball

/-!
# Ball evaluation of reflected expressions (milestone M1, fast path)

`IExpr.evalB p box` evaluates an `IExpr` in ball arithmetic (`B`), with
`IExpr.evalB_sound` proved once. Input boxes may be given as reference
intervals and converted with `B.ofFI` (`inBoxesB_ofFI`). The Boolean checkers
`checkNegB`, `checkPosB`, `checkLeRatB`, `checkGeRatB` are the fast analogues
of the `FI` checkers in `Hilbert16.Num.Expr`.
-/

namespace H16Num

namespace IExpr

/-- Ball semantics at precision `p` (structural recursion). -/
def evalB (p : ℕ) (box : List B) : IExpr → B
  | var i => box.getD i ⟨false, 0, 0⟩
  | int n => B.ofInt p n
  | rat n d => B.ofRat p n d
  | add a b => B.add (evalB p box a) (evalB p box b)
  | sub a b => B.sub (evalB p box a) (evalB p box b)
  | neg a => B.neg (evalB p box a)
  | mul a b => B.mul p (evalB p box a) (evalB p box b)
  | pow a k => B.npow p (evalB p box a) k
  | divNat a d => B.divNat (evalB p box a) d

abbrev InBoxesB (p : ℕ) (box : List B) (env : List ℝ) : Prop :=
  List.Forall₂ (fun b x => B.Mem p b x) box env

lemma getD_memB {p : ℕ} {box : List B} {env : List ℝ} (h : InBoxesB p box env) (i : ℕ) :
    B.Mem p (box.getD i ⟨false, 0, 0⟩) (env.getD i 0) := by
  induction h generalizing i with
  | nil => simp [B.Mem, val, zval]
  | cons hx _ ih =>
    cases i with
    | zero => simpa using hx
    | succ i => simpa using ih i

lemma inBoxesB_ofFI {p : ℕ} {box : List FI} {env : List ℝ} (h : InBoxes p box env) :
    InBoxesB p (box.map B.ofFI) env := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (B.mem_ofFI p hx) ih

/-- **Fundamental theorem of ball evaluation** (proved once). -/
theorem evalB_sound {p : ℕ} {box : List B} {env : List ℝ} (h : InBoxesB p box env) :
    ∀ e : IExpr, B.Mem p (evalB p box e) (evalR env e)
  | var i => getD_memB h i
  | int n => B.mem_ofInt p n
  | rat n d => B.mem_ofRat p n d
  | add a b => B.mem_add p (evalB_sound h a) (evalB_sound h b)
  | sub a b => B.mem_sub p (evalB_sound h a) (evalB_sound h b)
  | neg a => B.mem_neg p (evalB_sound h a)
  | mul a b => B.mem_mul p (evalB_sound h a) (evalB_sound h b)
  | pow a k => B.mem_npow p (evalB_sound h a) k
  | divNat a d => B.mem_divNat p d (evalB_sound h a)

def checkNegB (p : ℕ) (box : List B) (e : IExpr) : Bool := (evalB p box e).negB
def checkPosB (p : ℕ) (box : List B) (e : IExpr) : Bool := (evalB p box e).posB
def checkLeRatB (p : ℕ) (box : List B) (e : IExpr) (n : ℤ) (d : ℕ) : Bool :=
  (evalB p box e).leRatB p n d
def checkGeRatB (p : ℕ) (box : List B) (e : IExpr) (n : ℤ) (d : ℕ) : Bool :=
  (evalB p box e).geRatB p n d

theorem checkNegB_sound {p : ℕ} {box : List B} {e : IExpr} (hc : checkNegB p box e = true)
    {env : List ℝ} (h : InBoxesB p box env) : evalR env e < 0 :=
  B.neg_of_negB p hc (evalB_sound h e)

theorem checkPosB_sound {p : ℕ} {box : List B} {e : IExpr} (hc : checkPosB p box e = true)
    {env : List ℝ} (h : InBoxesB p box env) : 0 < evalR env e :=
  B.pos_of_posB p hc (evalB_sound h e)

theorem checkLeRatB_sound {p : ℕ} {box : List B} {e : IExpr} {n : ℤ} {d : ℕ}
    (hc : checkLeRatB p box e n d = true) {env : List ℝ} (h : InBoxesB p box env) :
    evalR env e ≤ (n : ℝ) / d :=
  B.le_of_leRatB p hc (evalB_sound h e)

theorem checkGeRatB_sound {p : ℕ} {box : List B} {e : IExpr} {n : ℤ} {d : ℕ}
    (hc : checkGeRatB p box e n d = true) {env : List ℝ} (h : InBoxesB p box env) :
    (n : ℝ) / d ≤ evalR env e :=
  B.ge_of_geRatB p hc (evalB_sound h e)

end IExpr

end H16Num
