import MindFormal.Tools.A617Transaction.SourceComparison
import MindFormal.Tools.MatrixExcursion
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory
open scoped NNReal

def sourceCycle : ℝ := 100*Real.log 2

theorem sourceCycle_pos : 0 < sourceCycle := by
  unfold sourceCycle
  positivity

theorem sourceCycle_exp (n : ℕ) :
    Real.exp (-((n:ℝ)/100)*sourceCycle)=(1/2:ℝ)^n := by
  rw [show -((n:ℝ)/100)*sourceCycle=(n:ℝ)*(-Real.log 2) by unfold sourceCycle; ring]
  rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
  norm_num

/-- Three finite integer repetition counts have strict contrasts on both
sides of the unequal-rate hump. Equal gains and positive equal increments
already suffice; no unequal read calibration is used. -/
theorem source_repetition_samples (Z : ℝ) {D : ℝ} (hD : 0 < D) :
    sourceContrast Z 1 1 D D (3/50) (1/20) 0 <
      sourceContrast Z 1 1 D D (3/50) (1/20) sourceCycle ∧
    sourceContrast Z 1 1 D D (3/50) (1/20) (2*sourceCycle) <
      sourceContrast Z 1 1 D D (3/50) (1/20) sourceCycle := by
  have h5 := sourceCycle_exp 5
  have h6 := sourceCycle_exp 6
  have h10 := sourceCycle_exp 10
  have h12 := sourceCycle_exp 12
  norm_num at h5 h6 h10 h12
  have hA : Real.exp (-(3/50:ℝ)*(2*sourceCycle))=(1/4096:ℝ) := by
    convert h12 using 1; congr 1; ring
  have hB : Real.exp (-(1/20:ℝ)*(2*sourceCycle))=(1/1024:ℝ) := by
    convert h10 using 1; congr 1; ring
  rw [neg_mul] at hA hB
  constructor <;> norm_num [sourceContrast,neg_mul,h5,h6,hA,hB] <;> linarith

/-- The finite original-source C7 bill can be made arbitrarily small
before the strictly positive amplitude is selected from the full drift
tolerance. Zero horizon is included. -/
theorem source_levels (H : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ,0 < L ∧ sourceExcursionFailure H (fun _ : Unit ↦ L) < η := by
  by_cases hH : H=0
  · exact ⟨1,by norm_num,by simpa [sourceExcursionFailure,hH] using hη⟩
  have hp : 0 < (H:ℝ) := NNReal.coe_pos.mpr (lt_of_le_of_ne zero_le (Ne.symm hH))
  let L := Real.sqrt (4*H/η)
  have hL : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hsq : L^2=4*H/η := Real.sq_sqrt (by positivity)
  have hexp : 2/η < Real.exp (2/η) := by linarith [Real.add_one_le_exp (2/η)]
  have hinv : Real.exp (-(2/η)) < η/2 := by
    rw [Real.exp_neg,←one_div,div_lt_iff₀ (Real.exp_pos _)]
    have hm := mul_lt_mul_of_pos_left hexp (show 0 < η/2 by positivity)
    have he : (η/2)*(2/η)=1 := by field_simp
    nlinarith
  refine ⟨L,hL,?_⟩
  have he : -L^2/(2*H)=-(2/η) := by rw [hsq]; field_simp; ring
  simp only [sourceExcursionFailure,hH,ite_false,Fintype.sum_unique,he]
  linarith

/-- The same level selection for any finite original-source or row
battery. This is a union bound, with no independence requirement. -/
theorem finite_source_levels (J : Type*) [Fintype J] (H : ℝ≥0)
    {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ,0 < L ∧ sourceExcursionFailure H (fun _ : J ↦ L) < η := by
  have hn : 0 ≤ (Fintype.card J:ℝ) := Nat.cast_nonneg _
  obtain ⟨L,hL,hbill⟩ := source_levels H
    (div_pos hη (show 0 < (Fintype.card J:ℝ)+1 by positivity))
  refine ⟨L,hL,?_⟩
  by_cases hH : H=0
  · simpa [sourceExcursionFailure,hH] using hη
  have he : sourceExcursionFailure H (fun _ : J ↦ L)=
      (Fintype.card J:ℝ)*sourceExcursionFailure H (fun _ : Unit ↦ L) := by
    simp [sourceExcursionFailure,hH]
  rw [he]
  have hb : sourceExcursionFailure H (fun _ : Unit ↦ L) < η/((Fintype.card J:ℝ)+1) := hbill
  have hsmall := mul_le_mul_of_nonneg_left hb.le hn
  have hstrict : (Fintype.card J:ℝ)*(η/((Fintype.card J:ℝ)+1)) < η := by
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity : 0 < (Fintype.card J:ℝ)+1)]
    nlinarith
  exact hsmall.trans_lt hstrict

end
end MindFormal.A617Transaction
