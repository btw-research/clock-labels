import Arithmetica.StrideRisk

/-! Every strongly connected balanced integer flow has the one-step bound.
    A periodic word with all labels present supplies a directed path for each pair. -/
namespace Arithmetica.Stride
open Finset
noncomputable section
variable {I : Type}

def reaches (c : I → I → ℕ) : Prop :=
  ∀ a b, ∃ (u : ℕ → I) (n : ℕ), u 0 = a ∧ u n = b ∧
    ∀ k < n, 0 < c (u k) (u (k+1))

theorem enter (c : I → I → ℕ) (hc : reaches c) (m : I → ℕ)
    (s : ℕ) (h : ∀ a, s ≤ m a) (a b : I) (ha : s < m a) (hb : m b = s) :
    ∃ i j, m j = s ∧ s < m i ∧ 0 < c i j := by
  by_contra bad
  obtain ⟨u,n,beg,last,e⟩ := hc a b
  have path (k : ℕ) (hk : k ≤ n) : s < m (u k) := by
    induction k with
    | zero => rwa [beg]
    | succ k ih =>
      have z := h (u (k+1))
      apply lt_of_le_of_ne z
      intro eq
      exact bad ⟨u k,u (k+1),eq.symm,ih (by omega),e k hk⟩
  have x := path n le_rfl
  rw [last, hb] at x
  exact lt_irrefl s x

variable [Fintype I] [Nonempty I]

theorem crossing (m : I → ℕ) (c : I → I → ℕ) (hc : reaches c)
    (nd : ¬ Fintype.card I ∣ ∑ i,m i) :
    ∃ i j, (∀ k,m j ≤ m k) ∧ m j < m i ∧ 0 < c i j := by
  obtain ⟨b,_,lo⟩ := exists_min_image univ m univ_nonempty
  have h (k : I) := lo k (mem_univ k)
  have large : ∃ a, m b < m a := by
    by_contra! h'
    have H (i : I) : m i = m b := le_antisymm (h' i) (h i)
    apply nd
    refine ⟨m b,?_⟩
    simp only [H, sum_const, card_univ, smul_eq_mul]
  obtain ⟨a,ha⟩ := large
  obtain ⟨i,j,e,hh,f⟩ := enter c hc m (m b) h a b ha rfl
  exact ⟨i,j,by rw [e]; exact h,by rw [e]; exact hh,f⟩

omit [Nonempty I] in
theorem small_cell (m : I → ℕ) (j : I) (h : ∀ k, m j ≤ m k) :
    m j ≤ (∑ i,m i) / Fintype.card I := by
  have a : Fintype.card I * m j ≤ ∑ i, m i := by
    simpa only [sum_const, card_univ, smul_eq_mul] using
      (sum_le_sum (s:=univ) (fun i _ => h i))
  rw [Nat.le_div_iff_mul_le (Fintype.card_pos_iff.mpr ⟨j⟩),mul_comm]
  exact a

theorem floor_bound (m : I → ℕ) (c : I → I → ℕ) (z : I → I → ℝ)
    (hm : ∀ i, 0 < m i) (hr : ∀ i, ∑ j,c i j = m i)
    (hc : ∀ j, ∑ i,c i j = m j) (walk : reaches c)
    (nd : ¬ Fintype.card I ∣ ∑ i,m i) :
    let q : ℝ := ((∑ i,m i) / Fintype.card I : ℕ)
    1 - (q/(q+1))^2 ≤ risk (fun i => m i) (fun i j => c i j) z := by
  intro q
  obtain ⟨i,j,hmin,hi,he⟩ := crossing m c walk nd
  have hq : (m j:ℝ) ≤ q := by
    unfold q
    exact_mod_cast small_cell m j hmin
  have pos : 0 < q := lt_of_lt_of_le (by exact_mod_cast hm j) hq
  have x : (m j:ℝ)/(m j+1) ≤ q/(q+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine (sub_le_sub_left (pow_le_pow_left₀ (by positivity) x 2) 1).trans ?_
  apply lower (fun k => (m k:ℝ)) (fun a b => (c a b:ℝ)) z _ _ _ _ i j
  · intro k
    exact_mod_cast hmin k
  · exact_mod_cast he
  · exact_mod_cast hi
  · intro k
    dsimp only
    exact_mod_cast hm k
  · intros
    positivity
  · intro a
    dsimp only
    exact_mod_cast hr a
  · intro b
    dsimp only
    exact_mod_cast hc b

#print axioms Arithmetica.Stride.enter
#print axioms Arithmetica.Stride.crossing
#print axioms Arithmetica.Stride.small_cell
#print axioms Arithmetica.Stride.floor_bound
end
end Arithmetica.Stride
