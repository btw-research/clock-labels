import Arithmetica.StrideMap

/-! A column certificate for normalized one-step error.
    Stationarity permits using a second forward map in the round-trip argument. -/
namespace Arithmetica.Stride
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem clash (d : I → ℝ) (hd : ∀ k, 0 ≤ d k)
    (i j : I) (hne : i ≠ j) : d i + d j ≤ ∑ k, d k := by
  rw [← sum_pair (f:=d) hne]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hd k

omit [DecidableEq I] in
theorem weights (p q : I → I → ℝ) (m : I → ℝ)
    (hm : ∀ i, 0 < m i) (flow : ∀ i j, m i * p i j = m j * q j i)
    (f : I → I) (hf : Function.Bijective f) :
    (∏ i, q (f i) i) = law p f := by
  have e : (∏ i, m (f i)) = ∏ i,m i := (Equiv.ofBijective f hf).prod_comp m
  apply mul_left_cancel₀ (ne_of_gt (prod_pos (s:=univ) (f:=m) (fun i _ => hm i)))
  unfold law
  calc
    _ = (∏ i, m (f i)) * ∏ i, q (f i) i := by rw [e]
    _ = _ := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_congr rfl (fun i _ => (flow i (f i)).symm)

theorem return_bound (p q : I → I → ℝ) (m : I → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ j i, 0 ≤ q j i)
    (ht : ∀ i, ∑ j, p i j = 1) (hu : ∀ j, ∑ i,q j i = 1)
    (hm : ∀ i, 0 < m i) (flow : ∀ i j, m i * p i j = m j * q j i)
    (j : I) (f : I → I) :
    1 - ∑ i, (1 - q (f i) i) ≤ ∑ i, if f i = j then p i j else 0 := by
  have nn (k : I) : 0 ≤ if f k = j then p k j else 0 := by
    split
    · exact hp k j
    · exact le_rfl
  by_cases h : Function.Injective f
  · have bij := Finite.injective_iff_bijective.mp h
    obtain ⟨i, hi⟩ := bij.2 j
    apply le_trans (union_bound (fun k => q (f k) k) (fun k => hq _ _)
      (fun k => single q hq hu _ _) univ)
    rw [weights p q m hm flow f bij]
    apply le_trans (below p hp ht f i)
    have b := single_le_sum (s:=univ) (f:=fun k => if f k = j then p k j else 0)
      (fun k _ => nn k) (mem_univ i)
    simpa [hi] using b
  · unfold Function.Injective at h
    push_neg at h
    obtain ⟨a,b,e,hne⟩ := h
    have l := clash (q (f b)) (hq (f b)) a b hne
    rw [hu] at l
    have r := clash (fun i => 1-q (f i) i)
      (fun i => sub_nonneg.mpr (single q hq hu _ _)) a b hne
    simp only [e] at r
    apply le_trans _ (sum_nonneg (fun k _ => nn k))
    linarith

theorem column (p q : I → I → ℝ) (m : I → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ j i, 0 ≤ q j i)
    (ht : ∀ i, ∑ j, p i j = 1) (hu : ∀ j, ∑ i,q j i = 1)
    (hm : ∀ i, 0 < m i) (flow : ∀ i j, m i * p i j = m j * q j i)
    (j : I) : 1 - ∑ i, ∑ k, p i k * (1 - q k i) ≤ ∑ i, (p i j)^2 := by
  have w := return_bound p q m hp hq ht hu hm flow j
  have a := sum_le_sum (s:=univ) fun f _ => mul_le_mul_of_nonneg_left (w f)
    (show 0 ≤ law p f from prod_nonneg (fun i _ => hp i (f i)))
  simp_rw [mul_sub,mul_one] at a
  rw [sum_sub_distrib, normalized p ht, cost p ht (fun i k => 1 - q k i),
    cost p ht (fun i k => if k = j then p i j else 0)] at a
  simpa [mul_ite,pow_two] using a

#print axioms Arithmetica.Stride.clash
#print axioms Arithmetica.Stride.weights
#print axioms Arithmetica.Stride.return_bound
#print axioms Arithmetica.Stride.column
end
end Arithmetica.Stride
