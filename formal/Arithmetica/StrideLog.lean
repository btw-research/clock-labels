import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The integer price of splitting one row of transition counts. -/
namespace Arithmetica.Stride
open Finset Real
noncomputable section

def fee (x : ℝ) := x * log x

theorem increment {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fee (x+a) + fee (x+b) ≤ fee x + fee (x+a+b) := by
  by_cases h : a+b=0
  · have qa : a=0 := by linarith
    have qb : b=0 := by linarith
    simp [qa,qb]
  have H : 0 < a+b := by positivity
  have pa := div_nonneg ha H.le
  have pb := div_nonneg hb H.le
  have eq : a/(a+b)+b/(a+b)=1 := by rw [← add_div,div_self h]
  have he : 0 ≤ x+a+b := by positivity
  have h₁ := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hx)
    (Set.mem_Ici.mpr he) pb pa (by rw [add_comm]; exact eq)
  have h₂ := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hx)
    (Set.mem_Ici.mpr he) pa pb eq
  have A : b/(a+b)*x + a/(a+b)*(x+a+b) = x+a := by field_simp; ring
  have B : a/(a+b)*x + b/(a+b)*(x+a+b) = x+b := by field_simp; ring
  simp only [smul_eq_mul,A,B] at h₁ h₂
  unfold fee
  linarith only [h₁,h₂,congrArg (fun z : ℝ => z*(x*log x)) eq,
    congrArg (fun z : ℝ => z*((x+a+b)*log (x+a+b))) eq]

theorem split_fee {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    fee a + fee b ≤ fee (a+b-1) := by
  have h := increment (x:=1) (a:=a-1) (b:=b-1)
    zero_le_one (by linarith) (by linarith)
  rw [show (1:ℝ)+(a-1)=a by ring,show (1:ℝ)+(b-1)=b by ring,
    show a+(b-1)=a+b-1 by ring,show fee 1=0 by simp [fee]] at h
  simpa using h

theorem price_up {q t : ℝ} (hq : 0 ≤ q) (ht : q+1 ≤ t) :
    fee (q+1) - fee q ≤ fee t - fee (t-1) := by
  have h := increment (x:=q) (a:=1) (b:=t-q-1) hq zero_le_one (by linarith)
  rw [show q+(t-q-1)=t-1 by ring,show q+1+(t-q-1)=t by ring] at h
  linarith

theorem mass_fee {I : Type} (u : I → ℝ) (s : Finset I)
    (h : ∀ i,0 ≤ u i) : ∑ i ∈ s, fee (u i) ≤ fee (∑ i ∈ s,u i) := by
  unfold fee
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rcases (h i).eq_or_lt with z|p
  · rw [← z]
    simp
  exact mul_le_mul_of_nonneg_left (log_le_log p
    (single_le_sum (fun k _ => h k) hi)) (h i)

theorem divided {I : Type} [Fintype I] (u : I → ℝ) (i : I)
    (h : ∀ k,0 ≤ u k) (a : 1 ≤ u i) (b : u i + 1 ≤ ∑ k,u k) :
    ∑ k, fee (u k) ≤ fee ((∑ k,u k)-1) := by
  classical
  rw [← add_sum_erase univ (fun k => fee (u k)) (mem_univ i),
      ← add_sum_erase univ u (mem_univ i)]
  have e := add_sum_erase univ u (mem_univ i)
  exact (add_le_add le_rfl (mass_fee u _ h)).trans (split_fee a (by linarith))

#print axioms Arithmetica.Stride.increment
#print axioms Arithmetica.Stride.split_fee
#print axioms Arithmetica.Stride.price_up
#print axioms Arithmetica.Stride.mass_fee
#print axioms Arithmetica.Stride.divided
end
end Arithmetica.Stride
