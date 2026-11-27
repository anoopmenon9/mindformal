import MindFormal.Tools.CompanionExchange.PresenceCode
import MindFormal.Tools.DeterministicBrownianShift.TubePrice

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory DeterministicBrownianShift.Joint
open scoped NNReal

/-- Only the printed differentiable, bounded presence path is data.
There is no Gaussian, moment, support or solution formula in this type. -/
abbrev C1Presence (H : ℝ≥0) :=
  {z : PresenceCode // (∀ s, HasDerivAt z.1 (z.2 s) s) ∧
    ∀ s ∈ Icc 0 (H : ℝ), z.1 s ∈ Icc (0 : ℝ) 1}

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

def brownianCode (hB : BrownianFiltration μ ℱ B) (ω : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ continuousSource hB () t ω, continuousSource_continuous hB () ω⟩

omit [IsProbabilityMeasure μ] in
theorem brownianCode_measurable (hB : BrownianFiltration μ ℱ B) :
    Measurable (brownianCode hB) :=
  ContinuousMap.measurable_iff_eval.mpr (continuousSource_measurable hB ())

theorem codedValue_hasLaw (hB : BrownianFiltration μ ℱ B)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (H : ℝ≥0) (p : C1Presence H) :
    HasLaw (codedValue η τ H p.val)
      (gaussianReal 0 (varianceClock η τ p.val.1 H).toNNReal) (μ.map (brownianCode hB)) := by
  have hm : Measurable (codedValue η τ H p.val) :=
    (codedValue_continuous η τ H).measurable.comp
      (f := fun w : C(ℝ≥0, ℝ) ↦ (p.val,w)) (measurable_const.prodMk measurable_id)
  have hr := pathValue_hasLaw hB hη hτ H p.val.1 p.val.2
    p.val.1.continuous p.val.2.continuous p.property.1 p.property.2
  have hc : HasLaw (fun ω ↦ codedValue η τ H p.val (brownianCode hB ω))
      (gaussianReal 0 (varianceClock η τ p.val.1 H).toNNReal) μ := by
    apply hr.congr
    filter_upwards [(hB.brownian ()).mk_ae_forall_eq] with ω hω
    exact congrArg (pathValue η τ p.val.1 p.val.2 H) (funext hω)
  exact HasLaw.comp_of_hasLaw_comp hm.aemeasurable
    (hasLaw_map (brownianCode_measurable hB).aemeasurable) HasLaw.id hc

/-- Independent random C1 presence paths yield the centered mixture
with the source's exact variance clock. Independence is the printed
subsystem hypothesis; the law, moments and interval positivity are proved.
No native tag is attached to this pure tool. -/
theorem independentPresence_mixture (hB : BrownianFiltration μ ℱ B)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) {H : ℝ≥0} (hH : 0 < H)
    (X : Ω → C1Presence H) (hX : Measurable X)
    (hi : IndepFun X (brownianCode hB) μ) :
    let V := fun ω ↦ codedValue η τ H (X ω).val (brownianCode hB ω)
    MemLp V 2 μ ∧ (∫ ω, V ω ∂μ) = 0 ∧
      Var[V; μ] = ∫ ω, varianceClock η τ (X ω).val.1 H ∂μ ∧
      ∀ a b : ℝ, a < b → 0 < μ {ω | V ω ∈ Ioo a b} := by
  let ν := μ.map X
  let ρ := μ.map (brownianCode hB)
  have : IsProbabilityMeasure ν := (hasLaw_map hX.aemeasurable).isProbabilityMeasure_iff.mp
    inferInstance
  have : IsProbabilityMeasure ρ :=
    (hasLaw_map (brownianCode_measurable hB).aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  let F : C1Presence H → C(ℝ≥0, ℝ) → ℝ := fun x w ↦ codedValue η τ H x.val w
  let Q : C1Presence H → ℝ≥0 := fun x ↦ (varianceClock η τ x.val.1 H).toNNReal
  have hF : Measurable (Function.uncurry F) :=
    (codedValue_continuous η τ H).measurable.comp
      (f := fun z : C1Presence H × C(ℝ≥0, ℝ) ↦ (z.1.val,z.2))
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hQ : Measurable Q := measurable_real_toNNReal.comp
    ((varianceClock_joint_continuous η τ H).measurable.comp
      (f := fun x : C1Presence H ↦ x.val.1) (measurable_fst.comp measurable_subtype_coe))
  have hpos (x : C1Presence H) : 0 < varianceClock η τ x.val.1 H :=
    varianceClock_positive η τ x.val.1.continuous (by exact_mod_cast hH)
  have hlaw x : HasLaw (F x) (gaussianReal 0 (Q x)) ρ := codedValue_hasLaw hB hη hτ H x
  have hb (x : C1Presence H) : (Q x : ℝ) ≤ varianceUpper η τ H := by
    change ((varianceClock η τ x.val.1 H).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (hpos x).le]
    exact varianceClock_bound hη hτ H x.val.1 x.property.2
  have hj : HasLaw (fun ω ↦ (X ω,brownianCode hB ω)) (ν.prod ρ) μ :=
    hi.hasLaw_prod (hasLaw_map hX.aemeasurable)
      (hasLaw_map (brownianCode_measurable hB).aemeasurable)
  obtain ⟨h2,hm,hv⟩ := gaussian_mixture_moments (ν := ν) (μ := ρ)
    F Q hF hQ hlaw (varianceUpper η τ H) hb
  refine ⟨hj.memLp_fun_comp h2, ?_, ?_, ?_⟩
  · exact (hj.integral_comp hF.aestronglyMeasurable).trans hm
  · have hvar : Var[fun ω ↦ codedValue η τ H (X ω).val (brownianCode hB ω); μ] =
        Var[Function.uncurry F; ν.prod ρ] :=
      (covariance_self (hF.comp_aemeasurable hj.aemeasurable)).symm.trans
        ((hj.covariance_fun_comp hF.aemeasurable hF.aemeasurable).trans
          (covariance_self hF.aemeasurable))
    rw [hvar, hv]
    change (∫ x, (Q x : ℝ) ∂μ.map X) = ∫ ω, varianceClock η τ (X ω).val.1 H ∂μ
    rw [integral_map hX.aemeasurable
      (f := fun x ↦ (Q x : ℝ))
      ((measurable_subtype_coe.comp hQ).aestronglyMeasurable :
        AEStronglyMeasurable (fun x ↦ (Q x : ℝ)) (μ.map X))]
    apply integral_congr_ae
    exact .of_forall fun ω ↦ Real.coe_toNNReal _ (hpos (X ω)).le
  · intro a b hab
    have hp := gaussian_mixture_interval (ν := ν) (μ := ρ) F Q hF hlaw
      (fun x ↦ ne_of_gt (Real.toNNReal_pos.mpr (hpos x))) hab
    have he := hj.measure_eq (p := fun z ↦ F z.1 z.2 ∈ Ioo a b) (hF measurableSet_Ioo)
    exact he.symm ▸ hp

end
end MindFormal.CompanionExchange
