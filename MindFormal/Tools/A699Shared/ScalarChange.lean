import MindFormal.Tools.A699Shared.ChangePrice
import MindFormal.Tools.A699Shared.ScalarRemoval
import MindFormal.Tools.A699Shared.PassageTime
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

def loadedCompactPath (G : ℝ) (H : ℝ≥0) (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    C(HorizonTime (H : ℝ), ℝ) :=
  ⟨fun t ↦ G * (w ⟨⟨t, t.property.1⟩, bot_le, t.property.2⟩ - w ⟨0, le_rfl, bot_le⟩),
    continuous_const.mul ((w.continuous.comp (by fun_prop)).sub continuous_const)⟩

theorem loadedCompactPath_zero (G : ℝ) (H : ℝ≥0) (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    loadedCompactPath G H w ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
  change G * (w ⟨0, le_rfl, bot_le⟩ - w ⟨0, le_rfl, bot_le⟩) = 0
  rw [sub_self, mul_zero]

theorem loadedCompactPath_measurable (G : ℝ) (H : ℝ≥0) :
    Measurable (loadedCompactPath G H) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((ContinuousMap.measurable_eval _).sub
    (ContinuousMap.measurable_eval _)).const_mul G

def referencePath (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    C(HorizonTime (H : ℝ), ℝ) := scalarOU H.coe_nonneg ν 0 0 (loadedCompactPath G H w)

theorem referencePath_measurable (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) :
    Measurable (referencePath ν G H) :=
  ou_path_measurable H.coe_nonneg ν 0 (fun _ ↦ 0) _ measurable_const
    (loadedCompactPath_measurable G H)

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

theorem bounded_target_integrable {T : ℝ≥0 → Ω → I → ℝ} (hT : Progressive ℱ T)
    (hb : ∀ t ω i, 0 ≤ T t ω i ∧ T t ω i ≤ 1) (H : ℝ≥0) (ω : Ω) (i : I) :
    IntervalIntegrable (fun t : ℝ ↦ T t.toNNReal ω i) volume 0 H := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le H.coe_nonneg]
  apply Integrable.of_bound
    ((((measurable_pi_apply i).comp (measurable_progressive_path hT ω)).comp
      measurable_real_toNNReal).aestronglyMeasurable.restrict) 1
  exact Eventually.of_forall fun t ↦ by
    change |T t.toNNReal ω i| ≤ 1
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hb t.toNNReal ω i).1] using
      (hb t.toNNReal ω i).2

/-- Finite-horizon identification of a bounded-target reflected family
under its derived equivalent law. Takes independent filtered Brownian
innovations, a full progressive target in [0,1], zero initial activities,
and their primitive reflected equations. Provides the joint law of the
constructed zero-target reflected OU family and a uniform error for every
measurable event on the original ground. The target may depend on every
source, writer and event in the filtration. No scalar law or successful
race is an input. A native consumer supplies the equations via its original
constant rows and the proved bounded native target adapter. -/
theorem scalar_change_law (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0)
    {G : ℝ} (hG : 0 < G) (H : ℝ≥0)
    {T : ℝ≥0 → Ω → I → ℝ} (hT : Progressive ℱ T)
    (hb : ∀ t ω i, 0 ≤ T t ω i ∧ T t ω i ≤ 1)
    (x : Ω → I → C(HorizonTime (H : ℝ), ℝ)) (hm : Measurable x)
    (hx0 : ∀ᵐ ω ∂μ, ∀ i, x ω i ⟨0, le_rfl, H.coe_nonneg⟩ = 0)
    (hx : ∀ᵐ ω ∂μ, ∀ i, ScalarDynamics H.coe_nonneg (x ω i)
      (loadedCompactPath G H (sourcePaths hB H ω i))
      (fun t ↦ ν * (T t.toNNReal ω i - (x ω i).IccExtend H.coe_nonneg t))) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ μ ∧ μ ≪ Q) ∧
      (∀ S : Set Ω, MeasurableSet S → |Q.real S - μ.real S| ≤
        Real.sqrt (Real.exp ((H : ℝ) * Fintype.card I * ((ν : ℝ) / G) ^ 2) - 1)) ∧
      IdentDistrib x (fun ω i ↦ referencePath ν G H (sourcePaths hB H ω i)) Q μ := by
  let U : ℝ≥0 := ⟨(ν : ℝ) / G, div_nonneg ν.coe_nonneg hG.le⟩
  let u : ℝ≥0 → Ω → I → ℝ := fun t ω ↦ (-(ν : ℝ) / G) • T t ω
  have hu : Progressive ℱ u := fun t ↦ (hT t).const_smul (-(ν : ℝ) / G)
  have hU (t : ℝ≥0) (ω : Ω) : ‖u t ω‖ ≤ U := by
    have hn : ‖T t ω‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hb t ω i).1] using (hb t ω i).2
    change ‖(-(ν : ℝ) / G) • T t ω‖ ≤ (ν : ℝ) / G
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg ν.coe_nonneg,
      abs_of_pos hG]
    exact mul_le_of_le_one_right (div_nonneg ν.coe_nonneg hG.le) hn
  obtain ⟨Q, hQ, hQμ, hprice, W, hW, hshift⟩ :=
    progressive_change_with_price hB hu U hU H
  refine ⟨Q, hQ, hQμ, hprice, ?_⟩
  have he : x =ᵐ[μ] fun ω i ↦ referencePath ν G H (W ω i) := by
    filter_upwards [hx, hx0, hshift, common_source_version hB] with ω hd hz hw hs
    funext i
    apply removed_target_eq H.coe_nonneg ν _
      (loadedCompactPath G H (sourcePaths hB H ω i))
      (loadedCompactPath G H (W ω i)) (fun t ↦ T t.toNNReal ω i)
      (bounded_target_integrable hT hb H ω i) (hd i) (hz i)
    intro t
    rw [loadedCompactPath_zero, loadedCompactPath_zero]
    change G * (W ω i ⟨⟨t, t.property.1⟩, bot_le, t.property.2⟩ - W ω i ⟨0, le_rfl, bot_le⟩) - 0 =
      G * (continuousSource hB i ⟨t, t.property.1⟩ ω - continuousSource hB i 0 ω) - 0 + _
    rw [hw i _, hw i _, hs i _, hs i _]
    simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero]
    rw [setIntegral_Ioc_timeMeasure]
    change G * (B i ⟨t, t.property.1⟩ ω -
        (∫ s in (0 : ℝ)..(t : ℝ), (-(ν : ℝ) / G) * T s.toNNReal ω i) - B i 0 ω) = _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    field_simp [hG.ne']
    ring
  have hRef : Measurable (fun w : I → C(Icc (0 : ℝ≥0) H, ℝ) ↦
      fun i ↦ referencePath ν G H (w i)) :=
    Measurable.of_eval fun i ↦ (referencePath_measurable ν G H).comp (measurable_pi_apply i)
  exact (IdentDistrib.of_ae_eq hm.aemeasurable (hQμ.1.ae_le he)).trans (hW.comp hRef)

end
end MindFormal.A699Shared
