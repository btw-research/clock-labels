import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Basic

/-! Translation count and its square, expressed without a choice of coordinates. -/
namespace Arithmetica.CodeIncidence
open Finset
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def hit (a x u : G) : ℝ := if a = u-x then 1 else 0
def count (s t : Finset G) (a : G) := ∑ x ∈ s, ∑ u ∈ t, hit a x u

theorem indicator (a x u : G) :
    hit a x u = if x+a = u then 1 else 0 := by
  simp only [hit,eq_sub_iff_add_eq,add_comm a x]

variable [Fintype G]

theorem oneHit (a u : G) : ∑ x, hit a x u = 1 := by
  have e : ∀ x, hit a x u = if x = u-a then 1 else 0 := fun x => by
    simp only [indicator,eq_sub_iff_add_eq]
  simp [e]

theorem matchSum (x y u v : G) :
    ∑ a, hit a x u * hit a y v = if x-y = u-v then 1 else 0 := by
  have e : u-x = v-y ↔ x-y = u-v := by
    rw [sub_eq_sub_iff_add_eq_add,sub_eq_sub_iff_add_eq_add]
    constructor <;> intro h <;> simpa only [add_comm] using h.symm
  simp [hit,ite_mul,e,show v-y = u-x ↔ x-y = u-v from eq_comm.trans e]

def alignments (s t : Finset G) : ℝ :=
  ∑ x ∈ s, ∑ u ∈ t, ∑ y ∈ s, ∑ v ∈ t, if x-y = u-v then 1 else 0

theorem square (s t : Finset G) :
    ∑ a, (count s t a)^2 = alignments s t := by
  have e (a : G) : (count s t a)^2 =
      ∑ x ∈ s, ∑ u ∈ t, ∑ y ∈ s, ∑ v ∈ t, hit a x u * hit a y v := by
    rw [sq,count,sum_mul]
    exact sum_congr rfl fun x _ => by
      rw [sum_mul]; simp only [mul_sum]
  simp only [e,alignments]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => matchSum _ _ _ _

end
end Arithmetica.CodeIncidence

#print axioms Arithmetica.CodeIncidence.indicator
#print axioms Arithmetica.CodeIncidence.oneHit
#print axioms Arithmetica.CodeIncidence.matchSum
#print axioms Arithmetica.CodeIncidence.square
