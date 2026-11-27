import MindFormal.Tools.CompanionExchange.CodedBank
import MindFormal.Tools.CompanionExchange.VectorMixture
import MindFormal.Tools.CompanionExchange.LinearSupport

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

def randomBank (hB : BrownianFiltration μ ℱ B) (η τ : ℝ) (H : ℝ≥0)
    (X : Ω → C1Presence H) (ω : Ω) : J → ℝ :=
  codedBank η τ H (X ω).val (sourceBank hB ω)

def meanClock (η τ : ℝ) (H : ℝ≥0) (X : Ω → C1Presence H) (μ : Measure Ω) : ℝ :=
  ∫ ω, varianceClock η τ (X ω).val.1 H ∂μ

theorem independentBank_statistics (hB : BrownianFiltration μ ℱ B)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) {H : ℝ≥0} (hH : 0 < H)
    (X : Ω → C1Presence H) (hX : Measurable X)
    (hi : IndepFun X (sourceBank hB) μ) :
    0 < meanClock η τ H X μ ∧
      (∀ j, MemLp (fun ω ↦ randomBank hB η τ H X ω j) 2 μ) ∧
      (∀ j, (∫ ω, randomBank hB η τ H X ω j ∂μ) = 0) ∧
      (∀ i j, cov[fun ω ↦ randomBank hB η τ H X ω i,
        fun ω ↦ randomBank hB η τ H X ω j; μ] =
          if i = j then meanClock η τ H X μ else 0) ∧
      (∀ U : Set (J → ℝ), IsOpen U → U.Nonempty →
        0 < μ {ω | randomBank hB η τ H X ω ∈ U}) := by
  let _ := Fintype.ofFinite J
  let ν := μ.map X
  let ρ := μ.map (sourceBank hB)
  have : IsProbabilityMeasure ν := (hasLaw_map hX.aemeasurable).isProbabilityMeasure_iff.mp
    inferInstance
  have : IsProbabilityMeasure ρ :=
    (hasLaw_map (sourceBank_measurable hB).aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  let F : C1Presence H → SourceBank J → J → ℝ := fun x w ↦ codedBank η τ H x.val w
  let Q : C1Presence H → ℝ≥0 := fun x ↦ (varianceClock η τ x.val.1 H).toNNReal
  have hF : Measurable (fun z : C1Presence H × SourceBank J ↦ F z.1 z.2) :=
    codedBank_measurable η τ H
  have hFj (j : J) : Measurable (fun z : C1Presence H × SourceBank J ↦ F z.1 z.2 j) :=
    (measurable_pi_apply j).comp hF
  have hQ : Measurable Q := measurable_real_toNNReal.comp
    ((varianceClock_joint_continuous η τ H).measurable.comp
      (f := fun x : C1Presence H ↦ x.val.1) (measurable_fst.comp measurable_subtype_coe))
  have hpos (x : C1Presence H) : 0 < varianceClock η τ x.val.1 H :=
    varianceClock_positive η τ x.val.1.continuous (by exact_mod_cast hH)
  have hposQ (x : C1Presence H) : 0 < (Q x : ℝ) := by
    change 0 < ((varianceClock η τ x.val.1 H).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (hpos x).le]
    exact hpos x
  have hlaw (x : C1Presence H) (j : J) : HasLaw (fun w ↦ F x w j)
      (gaussianReal 0 (Q x)) ρ := codedBank_coordinate_law hB hη hτ H x j
  have hfibre (x : C1Presence H) : iIndepFun (fun j w ↦ F x w j) ρ :=
    (iIndepFun_iff_hasLaw_pi_pi (hlaw x)).mpr (codedBank_law hB hη hτ H x)
  have hb (x : C1Presence H) : (Q x : ℝ) ≤ varianceUpper η τ H := by
    change ((varianceClock η τ x.val.1 H).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (hpos x).le]
    exact varianceClock_bound hη hτ H x.val.1 x.property.2
  have hj : HasLaw (fun ω ↦ (X ω,sourceBank hB ω)) (ν.prod ρ) μ :=
    hi.hasLaw_prod (hasLaw_map hX.aemeasurable)
      (hasLaw_map (sourceBank_measurable hB).aemeasurable)
  have hm (j : J) := gaussian_mixture_moments (ν := ν) (μ := ρ)
    (fun x w ↦ F x w j) Q (hFj j) hQ (fun x ↦ hlaw x j)
    (varianceUpper η τ H) hb
  have hq : (∫ x, (Q x : ℝ) ∂ν) = meanClock η τ H X μ := by
    change (∫ x, (Q x : ℝ) ∂μ.map X) = _
    rw [integral_map hX.aemeasurable (f := fun x ↦ (Q x : ℝ))
      ((measurable_subtype_coe.comp hQ).aestronglyMeasurable :
        AEStronglyMeasurable (fun x ↦ (Q x : ℝ)) (μ.map X))]
    apply integral_congr_ae
    exact .of_forall fun ω ↦ Real.coe_toNNReal _ (hpos (X ω)).le
  have hqi : Integrable (fun x ↦ (Q x : ℝ)) ν := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (measurable_subtype_coe.comp hQ).aestronglyMeasurable
      (varianceUpper η τ H)
    exact .of_forall fun x ↦ by
      change ‖(Q x : ℝ)‖ ≤ varianceUpper η τ H
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Q x).coe_nonneg] using hb x
  have hqp : 0 < ∫ x, (Q x : ℝ) ∂ν := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (Q x).coe_nonneg) hqi]
    have hs : Function.support (fun x ↦ (Q x : ℝ)) = univ := by
      ext x
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (hposQ x).ne'
    rw [hs, measure_univ]
    exact zero_lt_one
  refine ⟨hq ▸ hqp, ?_, ?_, ?_, ?_⟩
  · intro j
    exact hj.memLp_fun_comp (hm j).1
  · intro j
    exact (hj.integral_comp (hFj j).aestronglyMeasurable).trans (hm j).2.1
  · intro i j
    have hc := gaussian_vector_covariance (ν := ν) (μ := ρ) F Q hFj hQ hlaw hfibre
      (varianceUpper η τ H) hb i j
    have he := hj.covariance_fun_comp (hFj i).aemeasurable (hFj j).aemeasurable
    exact he.trans (hc.trans (by rw [hq]))
  · intro U hU hn
    have hp := gaussian_vector_open (ν := ν) (μ := ρ) F Q hF hlaw hfibre
      (fun x ↦ ne_of_gt (Real.toNNReal_pos.mpr (hpos x))) U hU hn
    have he := hj.measure_eq (p := fun z ↦ F z.1 z.2 ∈ U) (hF hU.measurableSet)
    exact he.symm ▸ hp

end
end MindFormal.CompanionExchange
