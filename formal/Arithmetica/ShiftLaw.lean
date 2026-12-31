import Arithmetica.ShiftError
import Arithmetica.CellOverlap
import Arithmetica.OverlapIndex

/-! Below one half the normalized left prediction problem forces an index equal to the number of labels, without commutativity, for at least four labels. -/
namespace Arithmetica.ShiftLaw
open Finset
noncomputable section

open scoped Classical
open Arithmetica.ShiftPairs Arithmetica.ShiftError Arithmetica.CellOverlap
open Arithmetica.OverlapGap

variable {G J : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype J] [Nonempty J]
variable {s : J → Finset G}

theorem mass (hs : ∀ i,(s i).Nonempty) (sz : ∑ i, (s i).card = Fintype.card G) :
    (Fintype.card J:ℝ)*(∑ a,coefficient s a) = Fintype.card G := by
  have h (i : J) : ∑ a, meet (s i) a / (s i).card = ((s i).card:ℝ) := by
    have hn : (0:ℝ) < (s i).card := by exact_mod_cast card_pos.mpr (hs i)
    rw [← sum_div,ShiftPairs.total,sq,mul_div_cancel_right₀ _ hn.ne']
  unfold coefficient
  rw [← sum_div,mul_div_cancel₀ _ (by positivity),sum_comm]
  simp only [h,← Nat.cast_sum,sz]

theorem residual (hs : ∀ i,(s i).Nonempty) (sz : ∑ i, (s i).card = Fintype.card G) :
    (Fintype.card J:ℝ)^2 * entropy (coefficient s) =
    (Fintype.card G:ℝ) * (Fintype.card J - retained s) := by
  have m := mass hs sz
  have z : ∑ a, (coefficient s a)^2 =
      (∑ a, (∑ i, meet (s i) a / (s i).card)^2) / (Fintype.card J:ℝ)^2 := by
    simp only [coefficient,div_pow,← sum_div]
  conv_lhs => simp only [entropy,mul_sub,mul_one,← sq,sum_sub_distrib]
  rw [z,equal,mul_sub,mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]
  rw [← m];ring

theorem subgroup [DecidableEq J] (c : G → J) (hc : Function.Surjective c)
    (hk : 4 ≤ Fintype.card J) (f : G → J → J → ℝ)
    (sm : risk (fun i => univ.filter (fun x => c x = i)) f < 1/2) :
    ∃ H : Subgroup G, Fintype.card G = Fintype.card J * Fintype.card H ∧
      ∀ a, a ∈ H ↔ 2/3 < coefficient (fun i => univ.filter (fun x => c x = i)) a := by
  let sets := fun i => univ.filter (fun x => c x = i)
  have hn (i : J) : (sets i).Nonempty := by
    obtain ⟨x,hx⟩ := hc i
    exact ⟨x,mem_filter.mpr ⟨mem_univ x,hx⟩⟩
  have sz : ∑ i, (sets i).card = Fintype.card G := by
    simpa [sets] using sum_fiberwise (univ : Finset G) c (fun _ => (1:ℕ))
  have hs := lt_of_le_of_lt (minimum hn f) sm
  rw [value hn (fun a j => incoming (c:=c) a (sets j))] at hs
  apply OverlapIndex.subgroup hk (rules hn) (mass hn sz)
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ Fintype.card J by positivity)
  rw [mass hn sz]
  nlinarith only [residual hn sz,mul_lt_mul_of_pos_left hs
    (show (0:ℝ) < Fintype.card G by positivity)]

end
end Arithmetica.ShiftLaw

#print axioms Arithmetica.ShiftLaw.mass
#print axioms Arithmetica.ShiftLaw.residual
#print axioms Arithmetica.ShiftLaw.subgroup
