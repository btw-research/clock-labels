import Arithmetica.OverlapGap

/-! A sharper overlap gap for a single set at relative energy deficit 5/36. -/
namespace Arithmetica.SeventhGap
open Finset
noncomputable section

open scoped Classical
open Arithmetica.OverlapGap
variable {G : Type} [Group G] [Fintype G] {p : G → ℝ}

theorem separate {z : ℝ} (sm : 36*z*(1-z) < 5*(1+z)) :
    z < 2/9 ∨ 5/8 < z := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

theorem avoid (v : Overlap p) (sm : 36 * entropy p < 5 * ∑ x,p x) (t : G) :
    p t < 2/9 ∨ 5/8 < p t := by
  apply separate
  have n : 0 < ∑ x,p x := lt_of_lt_of_le (show 0 < p 1 by rw [v.one];norm_num)
    (single_le_sum (f:=p) (fun x _ => v.pos x) (mem_univ _))
  have u := mul_lt_mul_of_pos_left sm (show 0 < 1+p t by linarith [v.pos t])
  exact lt_of_mul_lt_mul_right (by nlinarith only [price v t,u]) n.le

theorem rounded (v : Overlap p) (sm : 36 * entropy p < 5 * ∑ x,p x) :
    ∃ H : Subgroup G, (∀ t : H, 5/8 < p t) ∧
      (∀ t : {t : G // t ∉ H}, p t < 2/9) := by
  let H : Subgroup G := {
    carrier := {a | 5/8 < p a}
    one_mem' := by change 5/8 < p 1; rw [v.one];norm_num
    inv_mem' := by intro a ha;change 5/8 < p a⁻¹; rw [v.inv];exact ha
    mul_mem' := by
      intro a b ha hb
      change 5/8 < p a at ha
      change 5/8 < p b at hb
      exact (avoid v sm (a*b)).resolve_left (by linarith [v.triangle a b]) }
  refine ⟨H,fun t => t.property,fun t => ?_⟩
  exact (avoid v sm t.val).resolve_right t.property

end
end Arithmetica.SeventhGap

#print axioms Arithmetica.SeventhGap.separate
#print axioms Arithmetica.SeventhGap.avoid
#print axioms Arithmetica.SeventhGap.rounded
