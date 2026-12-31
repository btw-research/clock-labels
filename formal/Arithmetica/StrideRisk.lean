import Arithmetica.StrideReturn
import Arithmetica.StrideCell

/-! Risk in frequency-normalized units. Multiplying each score in column j by
    sqrt(N/m j) gives the predictor in the original one-hot coordinates. -/
namespace Arithmetica.Stride
open Finset
noncomputable section
variable {I : Type} [Fintype I]

def risk (m : I → ℝ) (c z : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j,(c i j * (1-z i j)^2 + (m i-c i j)*(z i j)^2) / m j

def pred (m : I → ℝ) (c : I → I → ℝ) (i j : I) := c i j / m i

def rev (m : I → ℝ) (c : I → I → ℝ) (j i : I) := c i j / m j

theorem regression (m : I → ℝ) (c z : I → I → ℝ) (hm : ∀ i, 0 < m i) :
    risk m c z = risk m c (pred m c) +
      ∑ i, ∑ j, m i / m j * (z i j - pred m c i j)^2 := by
  unfold risk pred
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hi := hm i
  have hj := hm j
  field_simp
  ring

theorem identity (m : I → ℝ) (c : I → I → ℝ) (hm : ∀ i, 0 < m i)
    (hr : ∀ i, ∑ j, pred m c i j = 1) (hc : ∀ j, ∑ i, rev m c j i = 1) :
    risk m c (pred m c) = ∑ i, ∑ j, pred m c i j * (1 - rev m c j i) := by
  have eq : (∑ i,∑ j, pred m c i j) = ∑ i,∑ j, rev m c j i := by
    rw [sum_comm (f:=fun i j => rev m c j i)]
    simp [hr,hc]
  have aux : risk m c (pred m c) =
      ∑ i,∑ j, (rev m c j i - pred m c i j * rev m c j i) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold pred rev
    have hi := hm i
    have hj := hm j
    field_simp
    ring
  rw [aux]
  simp_rw [mul_sub,mul_one,sum_sub_distrib]
  rw [eq]

theorem lower (m : I → ℝ) (c z : I → I → ℝ) (hm : ∀ i, 0 < m i)
    (hn : ∀ i j, 0 ≤ c i j) (hr : ∀ i, ∑ j, c i j = m i)
    (hc : ∀ j, ∑ i, c i j = m j) (i j : I)
    (hs : ∀ k, m j ≤ m k) (he : 1 ≤ c i j) (hi : m j+1 ≤ m i) :
    1 - (m j/(m j+1))^2 ≤ risk m c z := by
  classical
  have hp (a b : I) : 0 ≤ pred m c a b := div_nonneg (hn a b) (hm a).le
  have hq (b a : I) : 0 ≤ rev m c b a := div_nonneg (hn a b) (hm b).le
  have ht (a : I) : ∑ b, pred m c a b = 1 := by
    unfold pred
    rw [← sum_div, hr, div_self (hm a).ne']
  have hu (b : I) : ∑ a, rev m c b a = 1 := by
    unfold rev
    rw [← sum_div, hc, div_self (hm b).ne']
  have flow (a b : I) : m a * pred m c a b = m b * rev m c b a := by
    unfold pred rev
    rw [mul_div_cancel₀ _ (hm a).ne', mul_div_cancel₀ _ (hm b).ne']
  have x := column _ _ _ hp hq ht hu hm flow j
  rw [← identity m c hm ht hu] at x
  have y : ∑ k,(pred m c k j)^2 ≤ (m j/(m j+1))^2 :=
    cell (hm j) (fun k => c k j) m (fun k => hn k j) hs (hc j) i he hi
  rw [regression m c z hm]
  refine le_add_of_le_of_nonneg (by linarith) ?_
  exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (div_nonneg (hm a).le (hm b).le) (sq_nonneg _)

#print axioms Arithmetica.Stride.regression
#print axioms Arithmetica.Stride.identity
#print axioms Arithmetica.Stride.lower
end
end Arithmetica.Stride
