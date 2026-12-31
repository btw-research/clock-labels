import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One random successor for each label. Keep arbitrary code probabilities. -/
namespace Arithmetica.Stride
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def law (p : I → I → ℝ) (f : I → I) : ℝ := ∏ i, p i (f i)

theorem normalized (p : I → I → ℝ) (h : ∀ i, ∑ j, p i j = 1) :
    ∑ f, law p f = 1 := by
  unfold law
  rw [← Fintype.prod_sum (κ:=fun _ : I => I) p]
  simp [h]

theorem marginal (p : I → I → ℝ) (h : ∀ i, ∑ j, p i j = 1)
    (i : I) (u : I → ℝ) :
    (∑ f, law p f * u (f i)) = ∑ j, p i j * u j := by
  let b (k j : I) := p k j * (if k = i then u j else 1)
  have factor (f : I → I) : law p f * u (f i) = ∏ k, b k (f k) := by
    unfold law b
    rw [prod_mul_distrib]
    simp
  simp_rw [factor]
  rw [← Fintype.prod_sum (κ:=fun _ : I => I) b, prod_eq_single i]
  · simp [b]
  · intro k _ ne
    simp [b, ne, h]
  · simp

theorem cost (p : I → I → ℝ) (h : ∀ i, ∑ j,p i j = 1) (d : I → I → ℝ) :
    (∑ f, law p f * ∑ i,d i (f i)) = ∑ i, ∑ j, p i j * d i j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => marginal p h i (d i)

omit [DecidableEq I] in
theorem single (p : I → I → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (h : ∀ i, ∑ j,p i j = 1) (i j : I) : p i j ≤ 1 := by
  rw [← h i]
  exact single_le_sum (f:=p i) (fun k _ => hp i k) (mem_univ j)

theorem below (p : I → I → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (h : ∀ i, ∑ j,p i j = 1) (f : I → I) (i : I) : law p f ≤ p i (f i) := by
  unfold law
  rw [← mul_prod_erase univ (fun k => p k (f k)) (mem_univ i)]
  exact mul_le_of_le_one_right (hp i (f i)) (prod_le_one
    (fun k _ => hp k (f k)) (fun k _ => single p hp h k _))

omit [Fintype I] in
theorem union_bound (a : I → ℝ) (h : ∀ i, 0 ≤ a i) (ht : ∀ i, a i ≤ 1)
    (s : Finset I) : 1 - ∑ i ∈ s, (1-a i) ≤ ∏ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s outside ih =>
    rw [sum_insert outside,prod_insert outside]
    have e := prod_le_one (s:=s) (f:=a) (fun j _ => h j) (fun j _ => ht j)
    nlinarith [mul_nonneg (sub_nonneg.mpr (ht i)) (sub_nonneg.mpr e)]

#print axioms Arithmetica.Stride.normalized
#print axioms Arithmetica.Stride.marginal
#print axioms Arithmetica.Stride.cost
#print axioms Arithmetica.Stride.single
#print axioms Arithmetica.Stride.below
#print axioms Arithmetica.Stride.union_bound
end
end Arithmetica.Stride
