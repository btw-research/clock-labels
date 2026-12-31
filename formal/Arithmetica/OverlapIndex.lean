import Arithmetica.OverlapGap

/-! The overlap gap plus the integrality of an index forces the exact number of classes. -/
namespace Arithmetica.OverlapIndex
open Finset
noncomputable section

open Arithmetica.OverlapGap
open scoped Classical
variable {G : Type} [Group G] [Fintype G] {p : G → ℝ}

def upper (p : G → ℝ) := univ.filter (fun a => 2/3 < p a)

theorem estimate (v : Overlap p) (sm : 8*entropy p < ∑ x,p x) :
    |(∑ x,p x) - (upper p).card| ≤ 3/2*entropy p := by
  have e : ((upper p).card:ℝ) = ∑ x, if 2/3 < p x then (1:ℝ) else 0 := by
    rw [upper,card_filter,Nat.cast_sum]
    exact sum_congr rfl fun x _ => by simp
  rw [e,← sum_sub_distrib,entropy,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rcases avoid v sm x with s|l
  · rw [if_neg (by linarith),sub_zero,abs_of_nonneg (v.pos x)]
    nlinarith [mul_nonneg (v.pos x) (sub_nonneg.mpr s.le)]
  rw [if_pos l,abs_of_nonpos (sub_nonpos.mpr (v.cap x))]
  nlinarith [mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr (v.cap x))]

theorem integral {m s k : ℕ} (hs : 0 < s) (dv : s ∣ m)
    (u : |(m:ℝ)-(k:ℝ)*s| < s) : m = k*s := by
  obtain ⟨r,rfl⟩ := dv
  rw [Nat.cast_mul,abs_lt] at u
  have ss : (0:ℝ) < s := by exact_mod_cast hs
  rcases lt_trichotomy k r with h|h|h
  · have e : (k:ℝ)+1 ≤ r := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left e ss.le]
  · rw [h,mul_comm]
  have e : (r:ℝ)+1 ≤ k := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_left e ss.le]

theorem subgroup {k : ℕ} (hk : 4 ≤ k) (v : Overlap p)
    (tr : (k:ℝ)*(∑ x, p x) = Fintype.card G)
    (sm : 2*(k:ℝ)*entropy p < ∑ x, p x) :
    ∃ H : Subgroup G, Fintype.card G = k * Fintype.card H ∧
      ∀ a, a ∈ H ↔ 2/3 < p a := by
  have h : (4:ℝ) ≤ k := by exact_mod_cast hk
  have ne : 0 ≤ entropy p := sum_nonneg fun x _ =>
    mul_nonneg (v.pos x) (sub_nonneg.mpr (v.cap x))
  have gap8 : 8*entropy p < ∑ x,p x := by nlinarith
  let H : Subgroup G := {
    carrier := {a | 2/3 < p a}
    one_mem' := by change 2/3 < p 1;rw [v.one];norm_num
    inv_mem' := by intro x hx;change 2/3 < p x⁻¹; rw [v.inv];exact hx
    mul_mem' := by
      intro a b ha hb
      change 2/3 < p a at ha
      change 2/3 < p b at hb
      exact (avoid v gap8 (a*b)).resolve_left (by linarith [v.triangle a b]) }
  have card : Fintype.card H = (upper p).card := Fintype.card_subtype _
  have hh := estimate v gap8
  rw [← card] at hh
  have dv := H.card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at dv
  refine ⟨H,integral (Fintype.card_pos) dv ?_,fun _ => Iff.rfl⟩
  rw [← tr,← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ k)]
  have a := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ k by positivity)
  linarith [abs_le.mp hh]

end
end Arithmetica.OverlapIndex

#print axioms Arithmetica.OverlapIndex.estimate
#print axioms Arithmetica.OverlapIndex.integral
#print axioms Arithmetica.OverlapIndex.subgroup
