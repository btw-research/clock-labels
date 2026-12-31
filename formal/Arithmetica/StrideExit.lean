import Arithmetica.StrideFloor
import Arithmetica.StrideLog

/-! A largest cell must send at least one transition to a smaller cell. -/
namespace Arithmetica.Stride
open Finset
noncomputable section
variable {I : Type} [Fintype I]

def entropyTotal (m : I → ℕ) (c : I → I → ℕ) : ℝ :=
  ∑ i, (fee (m i) - ∑ j, fee (c i j))

omit [Fintype I] in
theorem leave (c : I → I → ℕ) (walk : reaches c) (m : I → ℕ)
    (a b : I) (hh : m b < m a) (top : ∀ k,m k ≤ m a) :
    ∃ i j, m i = m a ∧ m j < m i ∧ 0 < c i j := by
  by_contra bad
  obtain ⟨u,n,beg,last,e⟩ := walk a b
  have path (k : ℕ) (hk : k ≤ n) : m (u k) = m a := by
    induction k with
    | zero => rw [beg]
    | succ k ih =>
      refine le_antisymm (top _) ?_
      by_contra! x
      have h := ih (by omega)
      exact bad ⟨u k,u (k+1),h,by rwa [h],e k hk⟩
  have x := path n le_rfl
  rw [last] at x
  exact hh.ne x

variable [Nonempty I]

theorem high (m : I → ℕ) (c : I → I → ℕ) (walk : reaches c)
    (nd : ¬ Fintype.card I ∣ ∑ i,m i) :
    ∃ i j, ((∑ k,m k)/Fintype.card I < m i) ∧ m j < m i ∧ 0 < c i j := by
  obtain ⟨a,_,ma⟩ := exists_max_image univ m univ_nonempty
  have top (k : I) := ma k (mem_univ k)
  have l : ∃ b,m b < m a := by
    by_contra! hn
    have same (k : I) : m k = m a := le_antisymm (top k) (hn k)
    apply nd
    refine ⟨m a,?_⟩
    simp only [same,sum_const,card_univ,smul_eq_mul]
  obtain ⟨b,x⟩ := l
  obtain ⟨i,j,t,h,e⟩ := leave c walk m a b x top
  refine ⟨i,j,?_,h,e⟩
  rw [t]
  apply Nat.lt_of_mul_lt_mul_left (a:=Fintype.card I)
  have y : (∑ k,m k) ≤ Fintype.card I * m a := by
    simpa only [sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s:=univ) (fun k _ => top k))
  exact lt_of_lt_of_le (lt_of_le_of_ne (Nat.mul_div_le _ _)
    (fun he => nd ⟨_,he.symm⟩)) y

theorem entropy_floor (m : I → ℕ) (c : I → I → ℕ)
    (hr : ∀ i, ∑ j,c i j = m i) (hc : ∀ j, ∑ i,c i j = m j)
    (walk : reaches c) (nd : ¬ Fintype.card I ∣ ∑ i,m i) :
    let q : ℝ := ((∑ i,m i) / Fintype.card I : ℕ)
    fee (q+1) - fee q ≤ entropyTotal m c := by
  intro q
  obtain ⟨i,j,hi,hj,he⟩ := high m c walk nd
  have r (a : I) : ∑ b,(c a b:ℝ) = m a := by exact_mod_cast hr a
  have bound : c i j ≤ m j := by
    rw [← hc]
    exact single_le_sum (f:=fun a => c a j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have top : q+1 ≤ m i := by
    unfold q
    exact_mod_cast hi
  apply le_trans (price_up (by unfold q; positivity) top)
  have b : (c i j:ℝ)+1 ≤ ∑ k,(c i k:ℝ) := by
    rw [r]
    exact_mod_cast (lt_of_le_of_lt bound hj)
  have a : 1 ≤ (c i j:ℝ) := by exact_mod_cast he
  have z := divided (fun k => (c i k:ℝ)) j (by intro k; positivity) a b
  dsimp only at z
  rw [r] at z
  apply le_trans (sub_le_sub_left z (fee (m i)))
  unfold entropyTotal
  refine single_le_sum (f:=fun k => fee (m k) - ∑ l, fee (c k l)) ?_ (mem_univ i)
  intro k _
  have u := mass_fee (fun l => (c k l:ℝ)) univ (by intro l; positivity)
  dsimp only at u
  rw [r] at u
  exact sub_nonneg.mpr u

#print axioms Arithmetica.Stride.leave
#print axioms Arithmetica.Stride.high
#print axioms Arithmetica.Stride.entropy_floor
end
end Arithmetica.Stride
