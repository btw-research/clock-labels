import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar part of the sharp forbidden-index argument in docs/index-gap.md.
    x and y are masses divided by the rounded subgroup size. -/
namespace Arithmetica.IndexGap

open scoped Classical
variable {k x y c e L b : ℝ}

theorem enter_odd (hk : 5 ≤ k) (loss : L*(k+1) < k-1) : 36*L < 5*k := by
  apply lt_of_mul_lt_mul_right _ (show 0 < k+1 by linarith).le
  nlinarith [sq_nonneg (k-5)]

theorem enter_even (hk : 6 ≤ k) (loss : L*(k+1) < k-1/2) : 36*L < 5*k := by
  apply lt_of_mul_lt_mul_right _ (show 0 < k+1 by linarith).le
  nlinarith [sq_nonneg (k-6)]

theorem window (hx : 0 ≤ x) (small : 36*e < 5*(1-x+y))
    (price : 5*(x+y) ≤ 8*e) : 7*(x+y) < 2 := by
  linarith

theorem outside (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hu : c ≤ 1)
    (sz : 7*(x+y) < 2) (s : y=x+b)
    (price : x+y-2*x*x-2*x*y-c*y*y ≤ e) :
    b-c*b*b ≤ e := by
  have pos : 0 ≤ 2 - 2*x - 2*y - c*(y+b) := by
    rw [show b = y - x by linarith]
    nlinarith only [hx,hy,sz,mul_nonneg (sub_nonneg.mpr hu) hy,
      mul_nonneg hc hx]
  have eq : x+y-2*x*x-2*x*y-c*y*y =
      b-c*b*b + x*(2 - 2*x - 2*y - c*(y+b)) := by rw [s]; ring
  linarith [mul_nonneg hx pos]

theorem inside (hy : 0 ≤ y) (sz : 7*(x+y) < 2)
    (s : x=y+b) (price : x+y-2*x*x-2*x*y-y*y ≤ e) :
    b-2*b*b ≤ e := by
  have pos : 0 ≤ 2 - 4*b - 2*x - 3*y := by linarith
  have eq : x+y-2*x*x-2*x*y-y*y =
      b-2*b*b + y*(2 - 4*b - 2*x - 3*y) := by rw [s]; ring
  linarith [mul_nonneg hy pos]

theorem outside_far (hk : 0 < k) (sz : 7*b < 2) (j : 2 ≤ k*b)
    (price : b-b*b ≤ e) (loss : L*(1+b) = k*e) (hb : 0 ≤ b) :
    1 < L := by
  apply lt_of_mul_lt_mul_right _ (show 0 < 1+b by linarith).le
  nlinarith only [sz,loss,mul_le_mul_of_nonneg_left price hk.le,
    mul_le_mul_of_nonneg_right j (show 0 ≤ 1-b by linarith)]

theorem inside_far (hk : 0 < k) (sz : 7*b < 2) (j : 2 ≤ k*b)
    (price : b-2*b*b ≤ e) (loss : L*(1-b) = k*e) :
    1 < L := by
  apply lt_of_mul_lt_mul_right _ (show 0 < 1-b by linarith).le
  nlinarith only [sz,loss,mul_le_mul_of_nonneg_left price hk.le,
    mul_le_mul_of_nonneg_right j (show 0 ≤ 1-2*b by linarith)]

theorem next_index (j : k*b = 1) (price : b-c*b*b ≤ e)
    (loss : L*(k+1) = k^2*e) : k-c ≤ L*(k+1) := by
  rw [loss]
  have eq : k^2*(b-c*b*b) = k*(k*b)-c*(k*b)^2 := by ring
  have a := mul_le_mul_of_nonneg_left price (sq_nonneg k)
  rw [eq,j] at a
  linarith

theorem previous_index (hk : 5 ≤ k) (j : k*b = 1)
    (price : b-2*b*b ≤ e) (loss : L*(k-1) = k^2*e) :
    k-1/2 ≤ L*(k+1) := by
  have eq : k^2*(b-2*b*b) = k*(k*b)-2*(k*b)^2 := by ring
  have a := mul_le_mul_of_nonneg_left price (sq_nonneg k)
  rw [eq,j,← loss] at a
  apply le_of_mul_le_mul_right _ (show 0 < k-1 by linarith)
  nlinarith only [hk,mul_le_mul_of_nonneg_right a (show 0 ≤ k+1 by linarith)]

end Arithmetica.IndexGap

#print axioms Arithmetica.IndexGap.enter_odd
#print axioms Arithmetica.IndexGap.enter_even
#print axioms Arithmetica.IndexGap.window
#print axioms Arithmetica.IndexGap.outside
#print axioms Arithmetica.IndexGap.inside
#print axioms Arithmetica.IndexGap.outside_far
#print axioms Arithmetica.IndexGap.inside_far
#print axioms Arithmetica.IndexGap.next_index
#print axioms Arithmetica.IndexGap.previous_index
