import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-! A relative triangle inequality forces a gap in the normalized overlap of translates. -/
namespace Arithmetica.OverlapGap
open Finset
noncomputable section

theorem pair {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (t : a+b ≤ 1+z) (s : a+z ≤ 1+b) (r : b+z ≤ 1+a) :
    z*(1-z)*(a+b) ≤ (1+z)*(a*(1-a)+b*(1-b)) := by
  by_cases h : a+b ≤ 1-z
  · have e : a*a+b*b ≤ (1-z)*(a+b) := by
      nlinarith [mul_le_mul_of_nonneg_right h (add_nonneg ha hb), mul_nonneg ha hb]
    nlinarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 1+z by linarith),
      show 0 ≤ 2*z^2*(a+b) by positivity]
  have v : 0 ≤ (1+z)*(a+b)-(1-z)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ 1+z by linarith),
      mul_nonneg hz (show 0 ≤ 1-z by linarith)]
  have c : 0 ≤ (1-z)^2-(a-b)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-z-(a-b) by linarith)
      (show 0 ≤ 1-z+(a-b) by linarith)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr t) v,
    mul_nonneg (show 0 ≤ 1+z by linarith) c]

theorem gap {z : ℝ} (sm : 8*z*(1-z) < 1+z) : z < 1/4 ∨ 2/3 < z := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

variable {G : Type} [Group G] [Fintype G] {p : G → ℝ}

structure Overlap (p : G → ℝ) : Prop where
  pos : ∀ a, 0 ≤ p a
  cap : ∀ a, p a ≤ 1
  one : p 1 = 1
  inv : ∀ a, p a⁻¹ = p a
  triangle : ∀ a b, p a + p b ≤ 1+p (a*b)

def entropy (p : G → ℝ) := ∑ a, p a * (1-p a)

omit [Fintype G] in
theorem split (v : Overlap p) (x t : G) :
    p t * (1-p t) * (p x + p (x*t)) ≤
    (1+p t) * (p x * (1-p x) + p (x*t) * (1-p (x*t))) := by
  refine pair (v.pos _) (v.pos _) (v.pos _) ?_ (v.triangle _ _) ?_
  · simpa only [v.inv,inv_mul_cancel_left] using v.triangle x⁻¹ (x*t)
  simpa only [v.inv,mul_inv_cancel_right] using v.triangle (x*t) t⁻¹

theorem price (v : Overlap p) (t : G) :
    p t * (1-p t) * (∑ x, p x) ≤ (1+p t) * entropy p := by
  have k := sum_le_sum (s:=univ) (fun x _ => split v x t)
  have h (f : G → ℝ) : ∑ x, f (x*t) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.mulRight t) f
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,h p,h (fun x => p x*(1-p x))] at k
  unfold entropy
  linarith

theorem avoid (v : Overlap p) (sm : 8*entropy p < ∑ x,p x) (t : G) :
    p t < 1/4 ∨ 2/3 < p t := by
  apply gap
  have n : 0 < ∑ x,p x := lt_of_lt_of_le (show 0 < p 1 by rw [v.one];norm_num)
    (single_le_sum (f:=p) (fun x _ => v.pos x) (mem_univ _))
  have u := mul_lt_mul_of_pos_left sm (show 0 < 1+p t by linarith [v.pos t])
  exact lt_of_mul_lt_mul_right (by nlinarith only [price v t,u]) n.le

end
end Arithmetica.OverlapGap

#print axioms Arithmetica.OverlapGap.pair
#print axioms Arithmetica.OverlapGap.gap
#print axioms Arithmetica.OverlapGap.split
#print axioms Arithmetica.OverlapGap.price
#print axioms Arithmetica.OverlapGap.avoid
