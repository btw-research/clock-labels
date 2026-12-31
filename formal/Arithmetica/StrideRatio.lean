import Arithmetica.StrideExit
import Arithmetica.StrideWitness

/-! Categorical likelihood pays only for the split, independently of the
    destination cell sizes. A zero score on an actual edge has infinite cost
    and is outside the finite-score comparison. -/
namespace Arithmetica.Stride
open Finset Real
noncomputable section
variable {I : Type} [Fintype I]

theorem fork_entropy (m : I → ℕ) (c : I → I → ℕ)
    (i b d : I) (q : ℕ) (hne : b ≠ d)
    (hi : m i = q+1) (hb : c i b = q) (hd : c i d = 1)
    (z : ∀ k, k ≠ b → k ≠ d → c i k = 0)
    (nz : ∀ u,u ≠ i → ∃ a, c u a = m u ∧ ∀ k, k ≠ a → c u k = 0) :
    entropyTotal m c = fee (q+1) - fee q := by
  unfold entropyTotal
  rw [sum_eq_single i]
  · rw [two_places (fun k => fee (c i k)) b d hne (by
      intro k h₁ h₂
      simp [z k h₁ h₂,fee])]
    simp [hi,hb,hd,fee]
  · intro u _ hu
    obtain ⟨a,e,rest⟩ := nz u hu
    rw [sum_eq_single a]
    · simp [e]
    · intro k _ hk
      simp [rest k hk,fee]
    · simp
  · simp

theorem edge_log {a m z : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hz : 0 ≤ z)
    (hs : 0 < a → 0 < z) :
    a * log m - fee a ≤ -a * log z + (m*z-a) := by
  rcases ha.eq_or_lt with h|h
  · simpa [← h,fee] using mul_nonneg hm.le hz
  have pos := hs h
  have y := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (mul_pos hm pos) h)) h.le
  rw [log_div (mul_pos hm pos).ne' h.ne', log_mul hm.ne' pos.ne',
    mul_sub _ _ 1, mul_div_cancel₀ _ h.ne',mul_one] at y
  unfold fee
  linarith

theorem predictive_log (m : I → ℕ) (c : I → I → ℕ)
    (hm : ∀ i, 0 < m i) (hr : ∀ i, ∑ j,c i j = m i)
    (z : I → I → ℝ) (hz : ∀ i j, 0 ≤ z i j) (ht : ∀ i, ∑ j,z i j = 1)
    (hs : ∀ i j, 0 < c i j → 0 < z i j) :
    entropyTotal m c ≤ ∑ i,∑ j,-(c i j : ℝ) * log (z i j) := by
  refine sum_le_sum fun i _ => ?_
  have mass : ∑ j,(c i j:ℝ) = m i := by exact_mod_cast hr i
  have pos : (0:ℝ) < m i := by exact_mod_cast hm i
  have b := sum_le_sum (s:=univ) fun j _ =>
    edge_log (a:=(c i j:ℝ)) (by positivity) pos (hz i j)
      (fun h => hs i j (by exact_mod_cast h))
  rw [sum_sub_distrib,← sum_mul,mass,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,ht,mul_one,mass,sub_self,add_zero] at b
  exact b

#print axioms Arithmetica.Stride.fork_entropy
#print axioms Arithmetica.Stride.edge_log
#print axioms Arithmetica.Stride.predictive_log
end
end Arithmetica.Stride
