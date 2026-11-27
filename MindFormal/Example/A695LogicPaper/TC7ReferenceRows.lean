import MindFormal.Example.A695LogicPaper.TC7ReadGeometry

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests

/-- Suppressing the context exposes exactly the retained cue increment.
Every other active column has its original coefficient in both arms. -/
theorem small_reference_active (i j : Fin 6) (hj : j.val<3) :
    mindRelation (smallState 1) i j=armRow true i j := by
  by_cases hj2 : j=2
  · subst j
    simp only [armRow,ite_true,cueGain]
    ring
  · have hj3 : j≠3 := by intro h; subst j; norm_num at hj
    have hδ : retainedPerturbation i j=0 := by
      simp [retainedPerturbation,twoColumnDeficit,hj2,hj3]
    simp only [armRow,ite_eq_right hj2,add_zero]
    change equilibriumRow (1/2) tc7Levels (examinationDrives i) (tc7Levels i) j+
      retainedPerturbation i j*Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i*1)=
        equilibriumRow (1/2) tc7Levels (examinationDrives i) (tc7Levels i) j+
          retainedPerturbation i j*Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i*0)
    simp only [hδ,zero_mul]

/-- All cue changes on the examination reference are positive or zero
and bounded by the small positive write gain, including auxiliary rows. -/
theorem all_cue_gains : ∀ i,0 ≤ cueGain i ∧ cueGain i ≤ (writeGain : ℝ) := by
  intro i
  have hD : fullDeficit i∈Icc (0 : ℝ) 1 := by
    fin_cases i <;> norm_num [fullDeficit]
  have hx : tc7Levels i∈Icc (0 : ℝ) 1 := by
    fin_cases i <;> norm_num [tc7Levels]
  have hm : 0 ≤ (writeGain : ℝ) := by norm_num [writeGain]
  have hret0 := (Real.exp_pos (-(1/2 : ℝ)*tc7Levels i*(1/2))).le
  have hret1 : Real.exp (-(1/2 : ℝ)*tc7Levels i*(1/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
  have hcoef0 := mul_nonneg hD.1 hret0
  have hcoef1 := mul_le_mul hD.2 hret1 hret0 (by norm_num : (0 : ℝ) ≤ 1)
  have htime0 : 0 ≤ 1-Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i) := by
    have h := Real.exp_le_one_iff.mpr
      (show -(writeGain : ℝ)*(1/2)*tc7Levels i ≤ 0 by nlinarith [hx.1])
    linarith
  have htime1 : 1-Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i) ≤ (writeGain : ℝ) := by
    have h := Real.add_one_le_exp (-(writeGain : ℝ)*(1/2)*tc7Levels i)
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hm]
  have hmul := mul_le_mul_of_nonneg_right hcoef1 htime0
  rw [cueGain,cue_increment]
  simp only [mul_one]
  exact ⟨mul_nonneg hcoef0 htime0,by linarith⟩

theorem reference_auxiliary_active (i : Fin 6) (hi : 3 ≤ i.val) :
    mindRelation (smallState 1) i 0 ≤ 3/25 ∧
    mindRelation (smallState 1) i 1 ≤ 3/25 ∧
    mindRelation (smallState 1) i 2 ≤ -(4/5 : ℝ)+(writeGain : ℝ) := by
  have h := auxiliary_start_coefficients i hi
  rw [small_reference_active i 0 (by decide),small_reference_active i 1 (by decide),
    small_reference_active i 2 (by decide)]
  norm_num [armRow]
  exact ⟨h.1,h.2.1,by linarith [(all_cue_gains i).2]⟩

end
end MindFormal.A695LogicPaper.TC7
