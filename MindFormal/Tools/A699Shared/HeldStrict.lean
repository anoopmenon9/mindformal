import MindFormal.Tools.A699Shared.HeldLaw
import MindFormal.Tools.A699Shared.HeldControl
import MindFormal.Tools.BrownianTubeSupport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem heldEvent_iff (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (G : ℝ)
    (H : ℝ≥0) (start α T : ℝ) (ω : Ω) :
    ω ∈ heldEvent hB ν G H start α T ↔
      ∃ t, α ≤ heldPath ν G H T start (sourcePaths hB H ω ()) t :=
  compactFirstHit_horizon_iff H α _

omit [IsProbabilityMeasure μ] in
theorem heldEvent_mono (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (G : ℝ)
    (H : ℝ≥0) {start : ℝ} (hs : 0 ≤ start) (α : ℝ) :
    Monotone (heldEvent hB ν G H start α) := by
  intro T S hTS ω hω
  obtain ⟨t, ht⟩ := (heldEvent_iff hB ν G H start α T ω).mp hω
  exact (heldEvent_iff hB ν G H start α S ω).mpr
    ⟨t, ht.trans (held_target_order H.coe_nonneg ν hs hTS _ t)⟩

omit [IsProbabilityMeasure μ] in
/-- A Brownian tube around the explicit common control gives positive
mass where the higher held target arrives and the lower does not. The
reference and both margins are constructed from the primitive parameters;
neither a successful path nor a probability separation is a premise. -/
theorem heldEvent_difference_pos (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    {H : ℝ≥0} (hH : 0 < H) {start α T S : ℝ}
    (hs : 0 ≤ start) (ha : start < α) (hTS : T < S) :
    0 < μ (heldEvent hB ν G H start α S \ heldEvent hB ν G H start α T) := by
  obtain ⟨v, q, hq, hv0, hvT, hvS⟩ :=
    held_separating_control (show (0 : ℝ) < H from hH) hν hs ha hTS
  let y : ℝ≥0 → ℝ := fun t ↦ v.IccExtend H.coe_nonneg t / G
  have hy : Continuous y := ((v.IccExtend H.coe_nonneg).continuous.comp
    NNReal.continuous_coe).div_const G
  have hy0 : y 0 = 0 := by
    change v.IccExtend H.coe_nonneg (0 : ℝ) / G = 0
    rw [show v.IccExtend H.coe_nonneg (0 : ℝ) = v ⟨0, le_rfl, H.coe_nonneg⟩ from
      Set.IccExtend_val H.coe_nonneg v ⟨0, le_rfl, H.coe_nonneg⟩, hv0, zero_div]
  let ε := q / (4 * G)
  have hε : 0 < ε := div_pos hq (by positivity)
  have hp := BrownianTube.brownian_translatedTube (hB.brownian ()) y hy hy0 H hε
  apply hp.trans_le
  apply measure_mono_ae
  filter_upwards [common_source_version hB, (hB.brownian ()).eval_zero_ae_eq_zero]
    with ω hω h0
  intro htube
  let w := loadedCompactPath G H (sourcePaths hB H ω ())
  have he (t : HorizonTime (H : ℝ)) :
      |(w t - w ⟨0, le_rfl, H.coe_nonneg⟩) -
        (v t - v ⟨0, le_rfl, H.coe_nonneg⟩)| ≤ q / 4 := by
    have ht := htube ⟨t, t.property.1⟩ t.property.2
    have hyv : y ⟨t, t.property.1⟩ = v t / G := by
      change v.IccExtend H.coe_nonneg (t : ℝ) / G = _
      rw [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    rw [hyv] at ht
    have hw : w t = G * B () ⟨t, t.property.1⟩ ω := by
      change G * (continuousSource hB () ⟨t, t.property.1⟩ ω -
        continuousSource hB () 0 ω) = _
      rw [hω () _, hω () _, h0, sub_zero]
    rw [hw, loadedCompactPath_zero, hv0, sub_zero, sub_zero]
    have hx : G * B () ⟨t, t.property.1⟩ ω - v t =
        G * (B () ⟨t, t.property.1⟩ ω - v t / G) := by field_simp
    rw [hx, abs_mul, abs_of_pos hG]
    have hh := mul_le_mul_of_nonneg_left ht.le hG.le
    have hc : G * ε = q / 4 := by dsimp [ε]; field_simp
    rwa [hc] at hh
  have hclose (U : ℝ) (t : HorizonTime (H : ℝ)) :=
    held_driver_bound H.coe_nonneg ν U hs (by positivity : 0 ≤ q / 4) w v he t
  constructor
  · apply (heldEvent_iff hB ν G H start α S ω).mpr
    refine ⟨⟨H, H.coe_nonneg, le_rfl⟩, ?_⟩
    have hh := (abs_le.mp (hclose S ⟨H, H.coe_nonneg, le_rfl⟩)).1
    change α ≤ scalarOU H.coe_nonneg ν S start w _
    linarith
  · intro hh
    obtain ⟨t, ht⟩ := (heldEvent_iff hB ν G H start α T ω).mp hh
    have hc := (abs_le.mp (hclose T t)).2
    have hb := hvT t
    change α ≤ scalarOU H.coe_nonneg ν T start w t at ht
    linarith

/-- At positive rate, loading and deadline, the constructed reflected
passage probability is strictly increasing in the held target, for every
nonnegative start strictly below the bar. No no-arrival conditioning is
performed. Together with `heldPassage_continuous`, this supplies the inverse
and matched-view comparisons at the source's exact endpoint hypotheses. -/
theorem heldPassage_strictMono (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    {H : ℝ≥0} (hH : 0 < H) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α) :
    StrictMono (heldPassage hB ν G H start α) := by
  intro T S hTS
  have hp := heldEvent_difference_pos hB hν hG hH hs ha hTS
  have hr : 0 < μ.real (heldEvent hB ν G H start α S \ heldEvent hB ν G H start α T) :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  rw [measureReal_sdiff (heldEvent_mono hB ν G H hs α hTS.le)
    (heldEvent_measurable hB ν G H start α T)] at hr
  exact sub_pos.mp hr

end
end MindFormal.A699Shared
