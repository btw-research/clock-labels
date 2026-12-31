import Arithmetica.StrideExit

/-! A transitive permutation and a word on its states satisfy both bounds. -/
namespace Arithmetica.Stride
open Finset
noncomputable section

variable {X I : Type} [Fintype X] [DecidableEq I]

def mass (w : X → I) (i : I) : ℕ := ∑ x, if w x = i then 1 else 0
def edge (t : X ≃ X) (w : X → I) (i j : I) : ℕ :=
  ∑ x, (if w x = i then 1 else 0) * (if w (t x) = j then 1 else 0)

theorem onto (w : X → I) (hw : Function.Surjective w) (i : I) :
    0 < mass w i := by
  obtain ⟨x,h⟩ := hw i
  apply lt_of_lt_of_le _ (single_le_sum (s:=univ)
    (f:=fun z => if w z = i then (1:ℕ) else 0) (fun _ _ => Nat.zero_le _) (mem_univ x))
  simp [h]

theorem connected (t : X ≃ X) (w : X → I) (hw : Function.Surjective w)
    (cyclic : ∀ x y, ∃ n : ℕ,t^[n] x = y) : reaches (edge t w) := by
  intro i j
  obtain ⟨x,h⟩ := hw i
  obtain ⟨y,k⟩ := hw j
  obtain ⟨n,e⟩ := cyclic x y
  refine ⟨fun m => w (t^[m] x),n,h,(congrArg w e).trans k,?_⟩
  intro a _
  dsimp only
  rw [Function.iterate_succ_apply']
  unfold edge
  refine lt_of_lt_of_le ?_ (single_le_sum (s:=univ)
    (f:=fun z => (if w z = w (t^[a] x) then (1:ℕ) else 0) *
      (if w (t z) = w (t (t^[a] x)) then 1 else 0))
    (fun _ _ => Nat.zero_le _) (mem_univ (t^[a] x)))
  simp

variable [Fintype I]

theorem count_word (w : X → I) : ∑ i,mass w i = Fintype.card X := by
  unfold mass
  rw [sum_comm]
  simp

theorem rows (t : X ≃ X) (w : X → I) (i : I) :
    ∑ j,edge t w i j = mass w i := by
  unfold edge mass
  rw [sum_comm]
  simp_rw [← mul_sum]
  simp

theorem cols (t : X ≃ X) (w : X → I) (j : I) :
    ∑ i,edge t w i j = mass w j := by
  unfold edge mass
  rw [sum_comm]
  simp_rw [← sum_mul]
  simpa using t.sum_comp (fun y => if w y = j then (1:ℕ) else 0)

variable [Nonempty I]

theorem both (t : X ≃ X) (w : X → I) (hw : Function.Surjective w)
    (cyclic : ∀ x y, ∃ n : ℕ,t^[n] x = y) (nd : ¬ Fintype.card I ∣ Fintype.card X)
    (z : I → I → ℝ) :
    let q : ℝ := (Fintype.card X / Fintype.card I : ℕ)
    1 - (q/(q+1))^2 ≤ risk (fun i => mass w i) (fun i j => edge t w i j) z ∧
    fee (q+1) - fee q ≤ entropyTotal (mass w) (edge t w) := by
  have r := rows t w
  have s := cols t w
  have c := connected t w hw cyclic
  have d : ¬ Fintype.card I ∣ ∑ i, mass w i := by rwa [count_word]
  have a := floor_bound _ _ z (onto w hw) r s c d
  have b := entropy_floor _ _ r s c d
  rw [count_word] at a b
  exact ⟨a,b⟩

#print axioms Arithmetica.Stride.onto
#print axioms Arithmetica.Stride.connected
#print axioms Arithmetica.Stride.count_word
#print axioms Arithmetica.Stride.rows
#print axioms Arithmetica.Stride.cols
#print axioms Arithmetica.Stride.both
end
end Arithmetica.Stride
