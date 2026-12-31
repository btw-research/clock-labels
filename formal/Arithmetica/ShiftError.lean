import Arithmetica.ActionError
import Arithmetica.ShiftPairs

/-! The least expected error for an arbitrary finite group uses left multiplication by the given action. -/
namespace Arithmetica.ShiftError
open Finset
noncomputable section

open Arithmetica.ShiftPairs
open Arithmetica.ActionError (gain cost complete floor)
variable {G J : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype J]
def risk (s : J → Finset G) (f : G → J → J → ℝ) :=
  (∑ a, ∑ j, ∑ i, cost (s i).card (s j).card (count (s i) (s j) a) (f a i j)) /
    Fintype.card G

def best (s : J → Finset G) (a : G) (i j : J) :=
  count (s i) (s j) a / (s i).card

def retained (s : J → Finset G) :=
  (∑ a, ∑ j, ∑ i, gain (s i).card (s j).card (count (s i) (s j) a)) /
    Fintype.card G

variable {s : J → Finset G}

theorem minimum (hn : ∀ i, (s i).Nonempty) (f : G → J → J → ℝ) :
    risk s (best s) ≤ risk s f := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun a _ => sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  have hm : (0:ℝ) < (s i).card := by exact_mod_cast card_pos.mpr (hn i)
  have hd : (0:ℝ) < (s j).card := by exact_mod_cast card_pos.mpr (hn j)
  rw [complete hm hd]
  simp only [best, sub_self, show (0:ℝ)^2=0 by norm_num,mul_zero,add_zero]
  exact floor hm hd (count (s i) (s j) a) (f a i j)

theorem incoming {c : G → J} [DecidableEq J] (a : G) (t : Finset G) :
    ∑ i, count (univ.filter (fun x => c x = i)) t a = (t.card:ℝ) := by
  unfold count
  rw [sum_fiberwise,sum_comm]
  simp [once]

theorem value (hn : ∀ i, (s i).Nonempty)
    (mass : ∀ a j, ∑ i, count (s i) (s j) a = ((s j).card:ℝ)) :
    risk s (best s) = Fintype.card J - retained s := by
  have e (a : G) (i j : J) :
      cost (s i).card (s j).card (count (s i) (s j) a) (best s a i j) =
      count (s i) (s j) a / (s j).card - gain (s i).card (s j).card (count (s i) (s j) a) := by
    have hm : (0:ℝ) < (s i).card := by exact_mod_cast card_pos.mpr (hn i)
    have hd : (0:ℝ) < (s j).card := by exact_mod_cast card_pos.mpr (hn j)
    rw [complete hm hd]
    simp [best]
  have norm (a : G) (j : J) : ∑ i, count (s i) (s j) a / (s j).card = 1 := by
    rw [← sum_div,mass]
    exact div_self (by exact_mod_cast (card_pos.mpr (hn j)).ne')
  simp only [risk,e,sum_sub_distrib,norm,sub_div,retained]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [mul_div_cancel_left₀ _ (by positivity)]


theorem equal (s : J → Finset G) :
    retained s = (∑ t, (∑ i, meet (s i) t / (s i).card)^2) / Fintype.card G := by
  have h (t : G) : (∑ i, meet (s i) t / (s i).card)^2 =
      ∑ j, ∑ i, meet (s i) t / (s i).card * (meet (s j) t / (s j).card) := by
    rw [sq,mul_sum]
    simp only [sum_mul]
  simp only [retained,h]
  congr 1
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [gain,div_mul_div_comm,← sum_div,ShiftPairs.joint]

end
end Arithmetica.ShiftError

#print axioms Arithmetica.ShiftError.minimum
#print axioms Arithmetica.ShiftError.incoming
#print axioms Arithmetica.ShiftError.value
#print axioms Arithmetica.ShiftError.equal
