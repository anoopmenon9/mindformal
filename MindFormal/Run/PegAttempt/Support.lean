import MindFormal.Run.RestartedExcursion
import MindFormal.Tools.BrownianTubeSupport

set_option linter.style.header false

/-! Original-own-noise support for a fixed constant loading. This prices
all rows simultaneously and retains the same coupled world and full writers.
No native outcome or controlled law is assumed. -/
namespace MindFormal.PegAttempt
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A finite continuous source control has positive tube mass on the
original complete experiment. The row errors are the full L1 loading bill;
zero trace rows therefore have exactly zero error. -/
theorem own_control_tube (E : StateExperiment Ω N n T Λ J)
    (C : ConstantInstanceNoise E.mind)
    (control : J → ℝ≥0 → ℝ) (hc : ∀ j, Continuous (control j))
    (hzero : ∀ j, control j 0 = 0) {b : ℝ} (hb : 0 < b) :
    0 < E.ground.μ {ω | E.own.data.toPhysicalNoiseData.Good ω ∧
      ∀ t ≤ E.horizon, ∀ c,
        |(E.supportHistory ω).driver t c - (∑ j, C.matrix c j * control j t)| ≤
          (∑ j, |C.matrix c j|) * b} := by
  have hp := BrownianTube.joint_brownian_translatedTube
    E.ground.isBrownian E.ground.joint_independent control hc hzero E.horizon
    (fun _ ↦ b) (fun _ ↦ hb)
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [E.ownPath_constant C,
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω he hg hω
  refine ⟨hg, fun t ht c ↦ ?_⟩
  rw [E.own_driver_eq hg, he t ht]
  change |(∑ j, C.matrix c j * E.ground.brownian j t ω) -
    (∑ j, C.matrix c j * control j t)| ≤ _
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  calc
    _ ≤ ∑ j, |C.matrix c j * E.ground.brownian j t ω -
        C.matrix c j * control j t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |C.matrix c j| * b := Finset.sum_le_sum fun j _ ↦ by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hω j t ht).le (abs_nonneg _)

/-- The uniform loaded-driver tube is a measurable event. The native
solver's total continuous driver is used also on exceptional draws. -/
theorem own_control_tube_measurable (E : StateExperiment Ω N n T Λ J)
    (C : ConstantInstanceNoise E.mind)
    (control : J → ℝ≥0 → ℝ) (hc : ∀ j, Continuous (control j))
    {b : ℝ} (hb : 0 ≤ b) :
    MeasurableSet {ω | E.own.data.toPhysicalNoiseData.Good ω ∧
      ∀ t ≤ E.horizon, ∀ c,
        |(E.supportHistory ω).driver t c - (∑ j, C.matrix c j * control j t)| ≤
          (∑ j, |C.matrix c j|) * b} := by
  classical
  let S := E.own.data.toPhysicalNoiseData
  have hgood : MeasurableSet {ω | S.Good ω} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  have hm (t : ℝ≥0) (c : CoordinateIndex (Fin N) n T Λ) :
      Measurable (fun ω ↦ (E.supportHistory ω).driver t c) := by
    have he : (fun ω ↦ (E.supportHistory ω).driver t c) =
        (fun ω ↦ if S.Good ω then S.driver.path t ω c else 0) := by
      funext ω
      dsimp [PhysicalNoiseData.globalData,StateExperiment.supportHistory]
      split_ifs <;> rfl
    rw [he]
    exact Measurable.ite hgood
      (((S.driver.adapted c t).measurable).mono (S.filtration.le t) le_rfl) measurable_const
  let X := fun c ω ↦ BrownianTube.horizonPath
    (fun t ω ↦ (E.supportHistory ω).driver t c-∑ j, C.matrix c j*control j t)
    (fun ω ↦ (((continuous_apply c).comp (E.supportHistory ω).driver.continuous).sub
      (continuous_finsetSum _ (fun j _ ↦ (hc j).const_mul _)))) E.horizon ω
  have hX (c) : Measurable (X c) :=
    BrownianTube.measurable_horizonPath
      (fun t ↦ (hm t c).sub measurable_const) _ _
  have hset (c) : MeasurableSet {ω | ‖X c ω‖ ≤ (∑ j, |C.matrix c j|)*b} :=
    measurableSet_le (hX c).norm measurable_const
  have he : {ω | E.own.data.toPhysicalNoiseData.Good ω ∧
      ∀ t ≤ E.horizon, ∀ c,
        |(E.supportHistory ω).driver t c - (∑ j, C.matrix c j * control j t)| ≤
          (∑ j, |C.matrix c j|) * b} =
      {ω | S.Good ω} ∩ ⋂ c, {ω | ‖X c ω‖ ≤ (∑ j, |C.matrix c j|)*b} := by
    ext ω
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨hg,hw⟩
      refine ⟨hg,fun c ↦ (ContinuousMap.norm_le (X c ω) (by positivity)).mpr ?_⟩
      intro t
      exact hw t t.property.2 c
    · rintro ⟨hg,hw⟩
      refine ⟨hg,fun t ht c ↦ ?_⟩
      exact (ContinuousMap.norm_le (X c ω) (by positivity)).mp (hw c) ⟨t,bot_le,ht⟩
  rw [he]
  exact hgood.inter (MeasurableSet.iInter hset)

end
end MindFormal.PegAttempt
