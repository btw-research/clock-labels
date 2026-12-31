import Arithmetica.ShiftPairs
import Arithmetica.OverlapGap

/-! Averaged self-intersections on the right define a translation pseudometric. -/
namespace Arithmetica.CellOverlap
open Finset
noncomputable section

open Arithmetica.ShiftPairs
variable {G J : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype J]

def mark (s : Finset G) (x : G) : ℝ := if x ∈ s then 1 else 0

omit [Group G] in
theorem population (s : Finset G) : ∑ x, mark s x = (s.card:ℝ) := by
  rw [markFunc s]
  simp
where
  markFunc (s : Finset G) : (∑ x, mark s x) = (∑ x ∈ s, (1:ℝ)) := by
    simp only [mark,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem mask (s : Finset G) (t : G) :
    meet s t = ∑ x, mark s x * mark s (x*t) := by
  rw [point]
  simp only [mark,ite_mul,one_mul,zero_mul]
  conv_rhs => rw [← sum_filter,filter_mem_eq_inter,univ_inter]

omit [Fintype G] [Group G] in
theorem corners (s : Finset G) (x y z : G) :
    mark s x*mark s y + mark s y*mark s z ≤ mark s y + mark s x*mark s z := by
  by_cases a : x ∈ s <;> by_cases b : y ∈ s <;> by_cases c : z ∈ s <;>
    norm_num [a,b,c,mark]

theorem triangle (s : Finset G) (a b : G) :
    meet s a + meet s b ≤ (s.card:ℝ) + meet s (a*b) := by
  have h := sum_le_sum (s:=univ) (fun x _ => corners s x (x*a) (x*a*b))
  rw [sum_add_distrib,sum_add_distrib] at h
  have ha : ∑ x, mark s (x*a) = ∑ x,mark s x := Equiv.sum_comp (Equiv.mulRight a) (mark s)
  rw [ha] at h
  have e : (∑ x, mark s (x*a) * mark s (x*a*b)) = ∑ x, mark s x * mark s (x*b) :=
    Equiv.sum_comp (Equiv.mulRight a) (fun x => mark s x * mark s (x*b))
  rw [mask,mask,mask,← population,← e]
  simpa only [mul_assoc] using h

def coefficient (s : J → Finset G) (a : G) :=
  (∑ i, meet (s i) a / (s i).card) / Fintype.card J

omit [Fintype G] in
theorem basic (s : Finset G) (a : G) :
    0 ≤ meet s a ∧ meet s a ≤ (s.card:ℝ) := by
  rw [point]
  constructor
  · exact sum_nonneg fun i _ => by split <;> norm_num
  have h : (∑ x ∈ s, if x*a ∈ s then (1:ℝ) else 0) ≤ ∑ _x ∈ s, (1:ℝ) :=
    sum_le_sum fun x _ => by split <;> norm_num
  simpa using h

omit [Fintype G] in
theorem unit {s : J → Finset G} (hs : ∀ i, (s i).Nonempty) :
    (∑ i, meet (s i) 1 / (s i).card) = (Fintype.card J:ℝ) := by
  have eq (i : J) : meet (s i) 1 / (s i).card = 1 := by
    have h : (0:ℝ) < (s i).card := by exact_mod_cast card_pos.mpr (hs i)
    rw [point]
    have x : ∑ x ∈ s i, (if x*1 ∈ s i then (1:ℝ) else 0) = ∑ _ ∈ s i, (1:ℝ) :=
      sum_congr rfl fun x hx => by simp [hx]
    rw [x]
    simpa using div_self h.ne'
  simp [eq]

theorem rules [Nonempty J] {s : J → Finset G} (hs : ∀ i, (s i).Nonempty) :
    OverlapGap.Overlap (coefficient s) where
  pos a := div_nonneg (sum_nonneg fun i _ =>
    div_nonneg (basic (s i) a).1 (by positivity)) (by positivity)
  cap a := by
    rw [coefficient,div_le_iff₀ (by positivity),one_mul]
    calc
      _ ≤ ∑ _i : J, (1:ℝ) := sum_le_sum fun i _ => (div_le_iff₀
        (show (0:ℝ) < (s i).card by exact_mod_cast card_pos.mpr (hs i))).mpr
          (by simpa using (basic (s i) a).2)
      _ = _ := by simp
  one := by rw [coefficient,unit hs,div_self (by positivity)]
  inv a := by simp only [coefficient,ShiftPairs.inv]
  triangle a b := by
    simp only [coefficient,← add_div]
    rw [← div_self (by positivity : (Fintype.card J:ℝ) ≠ 0),← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    conv_rhs => arg 1;rw [← unit hs]
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← add_div,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : meet (s i) 1 = ((s i).card:ℝ) := by simp [point]
    rw [h]
    exact triangle _ _ _

end
end Arithmetica.CellOverlap

#print axioms Arithmetica.CellOverlap.population
#print axioms Arithmetica.CellOverlap.mask
#print axioms Arithmetica.CellOverlap.corners
#print axioms Arithmetica.CellOverlap.triangle
#print axioms Arithmetica.CellOverlap.basic
#print axioms Arithmetica.CellOverlap.unit
#print axioms Arithmetica.CellOverlap.rules
