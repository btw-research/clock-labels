import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the square of a column at a smallest cell with a larger predecessor. -/
namespace Arithmetica.Stride
open Finset
noncomputable section

theorem split_price {s a : ℝ} (ha : 1 ≤ a) (hs : a ≤ s) :
    (a/(s+1))^2 + ((s-a)/s)^2 ≤ (s/(s+1))^2 := by
  have h : 0 < s := by linarith
  have hp : 0 < s+1 := by positivity
  have eq :
      (s/(s+1))^2 - ((a/(s+1))^2 + ((s-a)/s)^2) =
        (s-a) * ((2*s^2+2*s+1)*(a-1)+s+1) / (s^2*(s+1)^2) := by
    field_simp
    ring
  have h₁ : 0 ≤ a-1 := sub_nonneg.mpr ha
  have h₂ : 0 ≤ s-a := sub_nonneg.mpr hs
  apply sub_nonneg.mp
  rw [eq]
  positivity

variable {I : Type} [Fintype I]

theorem cell {s : ℝ} (hs : 0 < s) (x m : I → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hm : ∀ k, s ≤ m k)
    (h : ∑ k,x k = s) (i : I) (ha : 1 ≤ x i) (hi : s+1 ≤ m i) :
    ∑ k, (x k / m k)^2 ≤ (s/(s+1))^2 := by
  classical
  have hz := add_sum_erase univ x (mem_univ i)
  have ht : (∑ k ∈ univ.erase i,x k) = s-x i := by linarith
  have part := sum_nonneg (s:=univ.erase i) (f:=x) fun k _ => hx k
  have tail : (∑ k ∈ univ.erase i, x k / m k) ≤ (s-x i)/s := by
    rw [← ht,sum_div]
    exact sum_le_sum fun k _ => div_le_div_of_nonneg_left (hx k) hs (hm k)
  have nn (k : I) : 0 ≤ x k / m k :=
    div_nonneg (hx k) (hs.le.trans (hm k))
  rw [← add_sum_erase univ (fun k => (x k/m k)^2) (mem_univ i)]
  apply le_trans _ (split_price ha (by linarith : x i ≤ s))
  apply add_le_add
  · exact pow_le_pow_left₀ (nn i)
      (div_le_div_of_nonneg_left (hx i) (by linarith) hi) _
  · exact (sum_sq_le_sq_sum_of_nonneg (fun k _ => nn k)).trans
      (pow_le_pow_left₀ (sum_nonneg fun k _ => nn k) tail _)

#print axioms Arithmetica.Stride.split_price
#print axioms Arithmetica.Stride.cell
end
end Arithmetica.Stride
