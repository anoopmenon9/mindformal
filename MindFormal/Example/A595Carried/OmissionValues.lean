import MindFormal.Example.A595Carried.OmissionReference
import MindFormal.Tools.A595Carried.HomogeneousIntegral

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N)

def valueField (s : State N) (i : Fin N) : ℝ :=
  mindTrace s i ()*(∑ j,(mindActivity s j-2*mindTrace s j ())*mindValue s j 0 ())

theorem reference_value_field (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    assembledDrift (reference P D).data ((reference P D).input t)
      ((reference P D).pulse t) ((reference P D).state t) (.inr (.inr (.inl (i,0,()))))=
      valueField ((reference P D).state t) i := by
  have hd (j : Fin N) :
      (reference P D).data.presenceDerivative (mindTrace ((reference P D).state t) j) ()=1 := by
    apply CoholdingExample.coefficients_presenceDerivative N base 1
    intro l
    cases l
    exact ((reference_caps P D t ht).2 j).1
  have he (j : Fin N) : assembledPresenceRate (reference P D).data
      ((reference P D).state t) j=
      mindActivity ((reference P D).state t) j-mindTrace ((reference P D).state t) j () := by
    simp only [assembledPresenceRate,Fintype.sum_unique,hd]
    have hr : (reference P D).data.rate ()=1 := by
      norm_num [reference,InputProgram.nativeReference,canonicalPresenceData,EquationInstance.drift,
        mind,CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData,base]
    rw [hr,one_mul,one_mul]
  have hp (r : Unit → ℝ) : (reference P D).data.presence r=r () := by
    simp [reference,InputProgram.nativeReference,canonicalPresenceData,EquationInstance.drift,
      mind,CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData]
  have hη : (reference P D).data.η 0=1 := by
    norm_num [reference,InputProgram.nativeReference,canonicalPresenceData,EquationInstance.drift,
      mind,CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData]
  have hτ : (reference P D).data.τ ()=1 := by
    norm_num [reference,InputProgram.nativeReference,canonicalPresenceData,EquationInstance.drift,
      mind,CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData]
  have hk (z : Fin 1 → ℝ) : (reference P D).data.response z 0=z 0 := by
    simp [reference,InputProgram.nativeReference,canonicalPresenceData,EquationInstance.drift,
      mind,CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData]
  have hu : (reference P D).data.reward ((reference P D).input t) 0=0 := by
    simp [reference,InputProgram.nativeReference,canonicalPresenceData,EquationInstance.drift,
      mind,CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData]
  simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,hp,hη,hk,assembledResidual,hu,he,hτ,
    zero_add,mul_one,div_one,valueField]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem valueField_bound (s : State N)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1) :
    ‖valueField s‖ ≤ (2*N)*‖fun j ↦ mindValue s j 0 ()‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hcoef (j : Fin N) : |mindActivity s j-2*mindTrace s j ()| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(hx j).1,(hx j).2,(hr j).1,(hr j).2]
  have hv (j : Fin N) : |mindValue s j 0 ()| ≤ ‖fun j ↦ mindValue s j 0 ()‖ :=
    norm_le_pi_norm (fun j ↦ mindValue s j 0 ()) j
  have hs : |∑ j,(mindActivity s j-2*mindTrace s j ())*mindValue s j 0 ()| ≤
      N*(2*‖fun j ↦ mindValue s j 0 ()‖) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin N,2*‖fun j ↦ mindValue s j 0 ()‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hcoef j) (hv j) (abs_nonneg _) (by norm_num)
      _ = _ := by simp
  unfold valueField
  rw [abs_mul,abs_of_nonneg (hr i).1]
  have hh := mul_le_mul_of_nonneg_left hs (hr i).1
  have hh' := mul_le_mul_of_nonneg_right (hr i).2
    (show 0 ≤ N*(2*‖fun j ↦ mindValue s j 0 ()‖) by positivity)
  nlinarith

/-- III remains the complete vector writer. Its zero reference value here
is the derived homogeneous solution under zero primary delivery; the
admitted mind still has a positive original innovation on every value row. -/
theorem reference_values_zero {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    mindValue ((reference P D).state t) i 0 ()=0 := by
  let f : ℝ → Fin N → ℝ := fun s j ↦ mindValue ((reference P D).state s) j 0 ()
  let F : ℝ → Fin N → ℝ := fun s ↦ valueField ((reference P D).state s)
  have hf : Continuous f := continuous_pi fun j ↦
    (continuous_apply _).comp (reference P D).state.continuous
  have hF : Continuous F := by
    unfold F valueField mindTrace mindActivity mindValue
    fun_prop
  have he (s : ℝ) (hs : s ∈ Icc 0 t) : f s=∫ z in (0:ℝ)..s,F z := by
    funext j
    have hp : (∫ z in (0:ℝ)..s,F z) j=∫ z in (0:ℝ)..s,F z j := by
      simpa only [ContinuousLinearMap.proj_apply] using
        ((ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm
          (hF.intervalIntegrable 0 s)).symm
    rw [hp]
    have h := D.program.reference_equation (mind N P 1)
      (admission N P (by norm_num)) (start N) s hs.1 (.inr (.inr (.inl (j,0,()))))
    change f s j=0+_+0 at h
    simp only [zero_add,add_zero] at h
    rw [h]
    apply intervalIntegral.integral_congr_Ioo_of_le hs.1
    intro z hz
    exact reference_value_field P D z hz.1.le j
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) : ‖F s‖ ≤ (2*N)*‖f s‖ :=
    valueField_bound _
      (fun j ↦ ⟨((reference_caps P D s hs.1).1 j).1,
        ((reference_caps P D s hs.1).1 j).2.trans (by nlinarith [sq_nonneg P.m])⟩)
      (reference_caps P D s hs.1).2
  have h := homogeneous_integral_zero hf (by positivity) (hF.intervalIntegrable 0 t) he hb t ⟨ht,le_rfl⟩
  exact congrFun h i

end
end MindFormal.A595Carried.Omission
