import Arithmetica.StrideRisk

/-! A single branching row. The rest of the chain has no squared error. -/
namespace Arithmetica.Stride
open Finset
noncomputable section

variable {I : Type} [Fintype I]

theorem two_places (d : I → ℝ) (i j : I) (hne : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → d k = 0) : ∑ k,d k = d i + d j := by
  classical
  rw [← sum_pair (f:=d) hne]
  symm
  apply sum_subset (subset_univ _)
  intro k _ hk
  simp at hk
  exact h k hk.1 hk.2

theorem price_exact (m : I → ℝ) (c : I → I → ℝ) (hm : ∀ i,0 < m i) :
    risk m c (pred m c) = ∑ i,∑ j,c i j / m j * (1 - c i j / m i) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold pred
  have hi := hm i
  have hj := hm j
  field_simp
  ring

theorem fork (m : I → ℝ) (c : I → I → ℝ) (hm : ∀ i,0 < m i)
    (i b d : I) (hne : b ≠ d) (z : ∀ k, k ≠ b → k ≠ d → c i k = 0)
    (nz : ∀ u,u ≠ i → ∀ k,c u k = 0 ∨ c u k = m u) :
    risk m c (pred m c) =
      c i b / m b * (1 - c i b / m i) + c i d / m d * (1 - c i d / m i) := by
  rw [price_exact m c hm, sum_eq_single i]
  · refine two_places _ _ _ hne (fun k hb hd => ?_)
    simp [z k hb hd]
  · intro u _ hu
    apply sum_eq_zero
    intro k _
    rcases nz u hu k with h|h
    · simp [h]
    · simp [h, (hm u).ne']
  · simp

theorem tie_values {q : ℝ} (h : 0 < q) :
    (q/q * (1-q/(q+1)) + 1/(q+1) * (1-1/(q+1)) = 1-(q/(q+1))^2) ∧
    (q/q * (1-q/(q+1)) + 1/1 * (1-1/(q+1)) = 1) ∧
    (q/(q+1) * (1-q/(q+1)) + 1/1 * (1-1/(q+1)) = 1-(1/(q+1))^2) := by
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem factors :
    50 < (1:ℝ)/(1-(99/(99+1))^2) ∧
    100 < (1:ℝ)/(1-(199/(199+1))^2) := by norm_num

#print axioms Arithmetica.Stride.two_places
#print axioms Arithmetica.Stride.price_exact
#print axioms Arithmetica.Stride.fork
#print axioms Arithmetica.Stride.tie_values
#print axioms Arithmetica.Stride.factors
end
end Arithmetica.Stride
