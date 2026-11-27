import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import MindFormal.Tools.ScalarExit.Scale
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-- An already known real statistic is constant on almost every conditional
fiber. This follows from the original diagonal law of the conditional kernel. -/
theorem conditional_fiber_constant {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (M : Ω → ℝ) (hM : Measurable[m] M) :
    ∀ᵐ ω ∂μ.trim hm, @Filter.Eventually Ω (fun z ↦ M z=M ω)
      (MeasureTheory.ae (condExpKernel (mΩ := mΩ) μ m ω)) := by
  have hdiag : @Measurable Ω (Ω×Ω) mΩ (m.prod mΩ) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have hfst : @Measurable (Ω×Ω) ℝ (m.prod mΩ) _ (fun p ↦ M p.1) := hM.comp measurable_fst
  have hsnd : @Measurable (Ω×Ω) ℝ (m.prod mΩ) _ (fun p ↦ M p.2) :=
    (hM.mono hm le_rfl).comp measurable_snd
  have hset : @MeasurableSet (Ω×Ω) (m.prod mΩ) {p | M p.2=M p.1} :=
    measurableSet_eq_fun hsnd hfst
  apply Measure.ae_ae_of_ae_compProd (μ := μ.trim hm) (κ := condExpKernel μ m)
    (p := fun p : Ω×Ω ↦ M p.2=M p.1)
  rw [compProd_trim_condExpKernel hm]
  exact (@ae_map_iff Ω (Ω×Ω) mΩ (m.prod mΩ) μ Function.diag
    (@Measurable.aemeasurable Ω (Ω×Ω) mΩ (m.prod mΩ) Function.diag μ hdiag)
    (fun p ↦ M p.2=M p.1) hset).mpr (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Conditional Hoeffding's lemma is derived from bounded report residuals.
The conditional mean is subtracted on each existing history fiber; no
independence or reset appears in the statement. -/
theorem conditional_bounded_subgaussian {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (X : Ω → ℝ) (hX : Measurable X)
    {a b : ℝ} (range : ∀ᵐ ω ∂μ, X ω ∈ Icc a b) :
    HasCondSubgaussianMGF m hm (fun ω ↦ μ[X | m] ω-X ω) ((‖b-a‖₊/2)^2) μ := by
  have hi : Integrable X μ := Integrable.of_mem_Icc a b hX.aemeasurable range
  let M := μ[X | m]
  have hM : Measurable[m] M := stronglyMeasurable_condExp.measurable
  have hMrange : ∀ᵐ ω ∂μ, M ω ∈ Icc a b := by
    have hlo := condExp_mono (m := m) (integrable_const a) hi (range.mono fun _ h ↦ h.1)
    have hhi := condExp_mono (m := m) hi (integrable_const b) (range.mono fun _ h ↦ h.2)
    rw [condExp_const hm a] at hlo
    rw [condExp_const hm b] at hhi
    exact hlo.and hhi
  have hY : Measurable (fun ω ↦ M ω-X ω) := (hM.mono hm le_rfl).sub hX
  have hYr : ∀ᵐ ω ∂μ, M ω-X ω ∈ Icc (a-b) (b-a) := by
    filter_upwards [range,hMrange] with ω hx hm'
    exact ⟨by linarith [hx.2,hm'.1],by linarith [hx.1,hm'.2]⟩
  have hk : ∀ᵐ ω ∂μ.trim hm, @Filter.Eventually Ω (fun z ↦ X z ∈ Icc a b)
      (MeasureTheory.ae (condExpKernel (mΩ := mΩ) μ m ω)) := by
    apply Measure.ae_ae_of_ae_comp
    rwa [condExpKernel_comp_trim hm]
  refine ⟨?_,?_⟩
  · intro t
    rw [condExpKernel_comp_trim hm]
    exact integrable_exp_mul_of_mem_Icc hY.aemeasurable hYr
  · filter_upwards [hk,conditional_fiber_constant μ hm M hM,
      condExp_ae_eq_trim_integral_condExpKernel hm hi] with ω hxr hfixed hmean
    let κ := condExpKernel μ m ω
    have hXi : Integrable X κ := Integrable.of_mem_Icc a b hX.aemeasurable hxr
    have hcenter : (∫ z, M ω-X z ∂κ)=0 := by
      rw [integral_sub (integrable_const _) hXi,integral_const]
      rw [show κ.real univ=1 by simp [κ,Measure.real],one_smul]
      exact sub_eq_zero.mpr hmean
    have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (measurable_const.sub hX).aemeasurable
      (hxr.mono fun z hz ↦ (show M ω-X z ∈ Icc (M ω-b) (M ω-a) from
        ⟨by linarith [hz.2],by linarith [hz.1]⟩)) hcenter
    have hwidth : (M ω-a)-(M ω-b)=b-a := by ring
    rw [hwidth] at hsub
    intro t
    have hid : mgf (fun z ↦ M z-X z) κ t=mgf (fun z ↦ M ω-X z) κ t := by
      apply integral_congr_ae
      exact hfixed.mono fun z hz ↦ by dsimp only; rw [hz]
    rw [hid]
    exact hsub.mgf_le t

end
end MindFormal.ScalarExit
