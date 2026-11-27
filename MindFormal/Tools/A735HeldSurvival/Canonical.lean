import MindFormal.Tools.A735HeldSurvival.HeldDensity
import MindFormal.Tools.A735HeldSurvival.Density
import MindFormal.Tools.A709HeldConcepts.PassageLaw
import BrownianMotion.Gaussian.BrownianMotion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G21, RT1.6's survival function and density as fixed functions. They are
computed once on Wiener's canonical ground; on every filtered Brownian ground
the held passage from rest has exactly this law. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld
open MindFormal.A699Shared DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

/-- Wiener's canonical source. -/
def canonSource : Unit → ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun _ ↦ ProbabilityTheory.brownian

theorem canonSource_continuous (w : ℝ≥0 → ℝ) : Continuous fun t ↦ canonSource () t w :=
  ProbabilityTheory.continuous_brownian w

instance : IsProbabilityMeasure (gaussianLimit : Measure (ℝ≥0 → ℝ)) :=
  ProbabilityTheory.isBrownianReal_brownian.isGaussianProcess.isProbabilityMeasure

theorem canon_ground : BrownianFiltration (gaussianLimit : Measure (ℝ≥0 → ℝ))
    (Filtration.natural ProbabilityTheory.brownian
      (fun t ↦ (ProbabilityTheory.measurable_brownian t).stronglyMeasurable)) canonSource :=
  BrownianFiltration.singleton_natural ProbabilityTheory.isBrownianReal_brownian
    ProbabilityTheory.measurable_brownian

/-- RT1.6's survival function `S(t)` of the held passage from rest to `c`. -/
def heldS (ν : ℝ≥0) (T ς c t : ℝ) : ℝ :=
  heldSurvival gaussianLimit ν T ς canonSource canonSource_continuous c t

/-- RT1.6's passage density `f = -S'`. -/
def heldF (ν : ℝ≥0) (T ς c t : ℝ) : ℝ :=
  lawDensity gaussianLimit (heldTime ν T ς canonSource canonSource_continuous c) t

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The global held path agrees with the compact held path of the source on
every horizon, on one almost-sure event. -/
theorem heldGlobal_compact (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T ς c : ℝ) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, (heldHit ν T ς B hc c ω ≤ s ↔ ω ∈ heldEvent hB ν ς s 0 c T) := by
  filter_upwards [common_source_version hB] with ω hω s
  let X := globalScalar ν T 0 (fun r ↦ ς * B () r ω) ((hc ω).const_mul ς)
  have hXc : Continuous X := globalScalar_continuous ν T le_rfl _ ((hc ω).const_mul ς)
  have hx := globalScalar_dynamics ν T le_rfl _ ((hc ω).const_mul ς) s
  have hshift : ScalarDynamics s.coe_nonneg (restrictScalar s X hXc)
      (loadedCompactPath ς s (sourcePaths hB s ω ()))
      (fun r ↦ ν * (T - X r.toNNReal)) := by
    apply scalarDynamics_driver_shift hx hx.integrable
    intro t
    simp only [sub_self, intervalIntegral.integral_zero, add_zero]
    change ς * (continuousSource hB () ⟨t, t.property.1⟩ ω - continuousSource hB () 0 ω) -
      ς * (continuousSource hB () 0 ω - continuousSource hB () 0 ω) =
        ς * B () t.val.toNNReal ω - ς * B () (0 : ℝ).toNNReal ω
    have ht : (⟨t, t.property.1⟩ : ℝ≥0) = t.val.toNNReal :=
      (Subtype.ext (Real.coe_toNNReal _ t.property.1)).symm
    rw [ht, Real.toNNReal_zero, hω () _, hω () _]
    ring
  have heq : restrictScalar s X hXc = heldPath ν ς s T 0 (sourcePaths hB s ω ()) := by
    apply held_scalar_eq s.coe_nonneg ν T le_rfl _ _ _ _
    · apply hshift.congr_forcing
      intro r hr
      simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem s.coe_nonneg _
        ⟨hr.1.le, hr.2.le⟩]
      rfl
    · change X (0 : ℝ).toNNReal = 0
      rw [Real.toNNReal_zero]
      exact globalScalar_zero ν T le_rfl _ _
  rw [heldEvent_iff, ← heq, heldHit, levelHit_le_iff (heldGlobal_continuous hc ν T ς ω)]
  constructor
  · rintro ⟨t, ht, hL⟩
    exact ⟨⟨t, t.coe_nonneg, by exact_mod_cast ht⟩, by
      change c ≤ X (t : ℝ).toNNReal
      rw [Real.toNNReal_coe]
      exact hL⟩
  · rintro ⟨t, hL⟩
    exact ⟨t.val.toNNReal, Real.toNNReal_le_iff_le_coe.mpr t.property.2, hL⟩

theorem heldTime_cdf (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {ς c : ℝ} (hς : ς ≠ 0)
    (hcpos : 0 < c) (s : ℝ≥0) :
    μ.real {ω | heldTime ν T ς B hc c ω ≤ s} = heldPassage hB ν ς s 0 c T := by
  have hnull := (held_passage_law hB hc ν T hς hcpos).1
  apply measureReal_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull, heldGlobal_compact hB hc ν T ς c]
    with ω hω he
  apply propext
  rw [← he s]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (show heldHit ν T ς B hc c ω ≠ ⊤ from hω)
  have hτ : heldTime ν T ς B hc c ω = t := by
    unfold heldTime
    rw [← ht]
    rfl
  rw [hτ, ← ht, WithTop.coe_le_coe, NNReal.coe_le_coe]

/-- On every filtered Brownian ground the held passage from rest has the
canonical law. -/
theorem heldTime_law_canonical (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {ς c : ℝ} (hς : ς ≠ 0)
    (hcpos : 0 < c) :
    μ.map (heldTime ν T ς B hc c) =
      gaussianLimit.map (heldTime ν T ς canonSource canonSource_continuous c) := by
  have hY := heldTime_measurable hB hc ν T ς c
  have hYc := heldTime_measurable canon_ground canonSource_continuous ν T ς c
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply hY measurableSet_Iic, Measure.map_apply hYc measurableSet_Iic]
  by_cases ha : a < 0
  · have h1 : heldTime ν T ς B hc c ⁻¹' Iic a = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact ha.trans_le (NNReal.coe_nonneg _)
    have h2 : heldTime ν T ς canonSource canonSource_continuous c ⁻¹' Iic a = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact ha.trans_le (NNReal.coe_nonneg _)
    rw [h1, h2, measure_empty, measure_empty]
  · have ha0 : 0 ≤ a := le_of_not_gt ha
    have hr1 := heldTime_cdf hB hc ν T hς hcpos a.toNNReal
    have hr2 := heldTime_cdf canon_ground canonSource_continuous ν T hς hcpos a.toNNReal
    rw [Real.coe_toNNReal _ ha0] at hr1 hr2
    rw [MindFormal.A709HeldConcepts.heldPassage_same_law hB canon_ground] at hr1
    have he : μ.real (heldTime ν T ς B hc c ⁻¹' Iic a) =
        gaussianLimit.real (heldTime ν T ς canonSource canonSource_continuous c ⁻¹' Iic a) :=
      hr1.trans hr2.symm
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),
      ← ENNReal.ofReal_toReal (measure_ne_top gaussianLimit _)]
    exact congrArg ENNReal.ofReal he

theorem heldSurvival_canonical (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {ς c : ℝ} (hς : ς ≠ 0)
    (hcpos : 0 < c) (t : ℝ) : heldSurvival μ ν T ς B hc c t = heldS ν T ς c t := by
  have hY := heldTime_measurable hB hc ν T ς c
  have hYc := heldTime_measurable canon_ground canonSource_continuous ν T ς c
  have h := congrArg (fun ρ : Measure ℝ ↦ ρ.real (Ioi t))
    (heldTime_law_canonical hB hc ν T hς hcpos)
  simp only [Measure.real, Measure.map_apply hY measurableSet_Ioi,
    Measure.map_apply hYc measurableSet_Ioi] at h
  exact h

theorem heldDensity_canonical (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {ς c : ℝ} (hς : ς ≠ 0)
    (hcpos : 0 < c) : lawDensity μ (heldTime ν T ς B hc c) = heldF ν T ς c := by
  funext t
  unfold lawDensity heldF lawDensity
  rw [heldTime_law_canonical hB hc ν T hς hcpos]

end
end MindFormal.A735HeldSurvival
