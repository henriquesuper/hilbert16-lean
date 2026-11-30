/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.Jets

/-!
# Faster coefficient sums for the jet recurrence (milestone M3)

`Ar.convF xs ys = fold (+) 0 (zipWith (·) xs ys.reverse)` replaces the index-based Cauchy
product `Ar.conv` (which calls `List.getD` twice per term). On lists of length `k + 1` the two
are **equal** for every arithmetic `A` (`convF_eq`), hence `jetsF = jets` (`jetsF_eq`), and all
soundness results transfer verbatim (`jets_relF`). In the kernel `jetsF` is ≈ 40 % faster.
-/

namespace H16Num

namespace Ar

variable {α : Type} (A : Ar α)

/-- Cauchy product by zipping with the reversed list. -/
def convF (xs ys : List α) : α := (List.zipWith A.mul xs ys.reverse).foldl A.add A.zero

/-- `next` with `convF`. -/
def nextF (Q : QF α) (xs ys : List α) (k : ℕ) : α × α :=
  let xk := xs.getD k A.zero
  let yk := ys.getD k A.zero
  let xx := A.convF xs xs
  let xy := A.convF xs ys
  let yy := A.convF ys ys
  (A.divN (A.row Q.a₁ Q.a₂ Q.a₃ Q.a₄ Q.a₅ xk yk xx xy yy) (k + 1),
   A.divN (A.row Q.b₁ Q.b₂ Q.b₃ Q.b₄ Q.b₅ xk yk xx xy yy) (k + 1))

/-- `jets` with `convF`. -/
def jetsF (Q : QF α) (x₀ y₀ : α) : ℕ → List α × List α
  | 0 => ([x₀], [y₀])
  | k + 1 =>
    let J := jetsF Q x₀ y₀ k
    let n := A.nextF Q J.1 J.2 k
    (J.1 ++ [n.1], J.2 ++ [n.2])

theorem convF_eq {k : ℕ} {xs ys : List α} (hx : xs.length = k + 1) (hy : ys.length = k + 1) :
    A.convF xs ys = A.conv xs ys k := by
  have hz : List.zipWith A.mul xs ys.reverse =
      (List.range (k + 1)).map fun i => A.mul (xs.getD i A.zero) (ys.getD (k - i) A.zero) := by
    apply List.ext_getElem
    · simp [hx, hy]
    · intro i h1 h2
      have hi : i < k + 1 := by simpa using h2
      simp only [List.getElem_zipWith, List.getElem_reverse, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
      congr 2
      omega
  unfold convF conv
  rw [hz, List.foldl_map]

theorem nextF_eq (Q : QF α) {k : ℕ} {xs ys : List α} (hx : xs.length = k + 1)
    (hy : ys.length = k + 1) : A.nextF Q xs ys k = A.next Q xs ys k := by
  simp only [nextF, next, A.convF_eq hx hx, A.convF_eq hx hy, A.convF_eq hy hy]

theorem jetsF_eq (Q : QF α) (x₀ y₀ : α) : ∀ k, A.jetsF Q x₀ y₀ k = A.jets Q x₀ y₀ k
  | 0 => rfl
  | k + 1 => by
    obtain ⟨h1, h2⟩ := A.jets_length Q x₀ y₀ k
    simp only [jetsF, jets, jetsF_eq Q x₀ y₀ k, A.nextF_eq Q h1 h2]

end Ar

theorem jets_relF {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {X Y : B} {x y : ℝ}
    (hx : B.Mem p X x) (hy : B.Mem p Y y) (k : ℕ) :
    List.Forall₂ (fun b x => B.Mem p b x) ((ballAr p).jetsF QB X Y k).1
        (realAr.jets Q x y k).1 ∧
      List.Forall₂ (fun b x => B.Mem p b x) ((ballAr p).jetsF QB X Y k).2
        (realAr.jets Q x y k).2 := by
  rw [Ar.jetsF_eq]; exact jets_rel hQ hx hy k

end H16Num
