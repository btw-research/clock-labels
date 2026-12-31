import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-! Coincidences under a left action can be counted by common right differences, including in a noncommuting group. -/
namespace Arithmetica.ShiftPairs
open Finset
noncomputable section

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def left (a x u : G) : ℝ := if a = u*x⁻¹ then 1 else 0
def right (t x y : G) : ℝ := if t = x⁻¹*y then 1 else 0
def count (s t : Finset G) (a : G) := ∑ x ∈ s, ∑ u ∈ t, left a x u
def meet (s : Finset G) (t : G) := ∑ x ∈ s, ∑ y ∈ s, right t x y

theorem once (a u : G) : ∑ x, left a x u = 1 := by
  have e : ∀ x, a = u*x⁻¹ ↔ x = a⁻¹*u := fun x => by
    rw [eq_mul_inv_iff_mul_eq,eq_inv_mul_iff_mul_eq]
  simp [left,e]

theorem compare (x u y v : G) :
    ∑ a, left a x u * left a y v = ∑ t, right t x y * right t u v := by
  have e : u*x⁻¹ = v*y⁻¹ ↔ x⁻¹*y = u⁻¹*v := by
    rw [eq_mul_inv_iff_mul_eq,eq_inv_mul_iff_mul_eq,mul_assoc]
  simp [left,right,ite_mul,e,show v*y⁻¹ = u*x⁻¹ ↔ u⁻¹*v = x⁻¹*y from
    eq_comm.trans (e.trans eq_comm)]

theorem joint (s t : Finset G) :
    ∑ a, (count s t a)^2 = ∑ g, meet s g * meet t g := by
  have a (w : G) : (count s t w)^2 =
      ∑ x ∈ s, ∑ u ∈ t, ∑ y ∈ s, ∑ v ∈ t, left w x u * left w y v := by
    rw [sq,count,sum_mul]
    exact sum_congr rfl fun x _ => by rw [sum_mul];simp only [mul_sum]
  have b (g : G) : meet s g * meet t g =
      ∑ x ∈ s, ∑ u ∈ t, ∑ y ∈ s, ∑ v ∈ t, right g x y * right g u v := by
    rw [meet,meet,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
  simp only [a,b]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun v _ => compare _ _ _ _

theorem total (s : Finset G) : ∑ t, meet s t = (s.card:ℝ)^2 := by
  unfold meet
  rw [sum_comm]
  conv_lhs => arg 2; ext x;rw [sum_comm]
  simp [right,sq]

omit [Fintype G] in
theorem point (s : Finset G) (t : G) :
    meet s t = ∑ x ∈ s, if x*t ∈ s then (1:ℝ) else 0 := by
  simp only [meet,right,eq_inv_mul_iff_mul_eq,ite_mul]
  exact sum_congr rfl fun x _ => by simp

omit [Fintype G] in
theorem inv (s : Finset G) (t : G) : meet s t⁻¹ = meet s t := by
  unfold meet
  rw [sum_comm]
  have e (x y : G) : t⁻¹ = y⁻¹*x ↔ t = x⁻¹*y := by
    rw [inv_eq_iff_eq_inv,mul_inv_rev,inv_inv]
  simp only [right,e]

end
end Arithmetica.ShiftPairs

#print axioms Arithmetica.ShiftPairs.once
#print axioms Arithmetica.ShiftPairs.compare
#print axioms Arithmetica.ShiftPairs.joint
#print axioms Arithmetica.ShiftPairs.total
#print axioms Arithmetica.ShiftPairs.point
#print axioms Arithmetica.ShiftPairs.inv
