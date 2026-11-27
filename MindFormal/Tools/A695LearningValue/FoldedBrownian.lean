import MindFormal.Tools.BrownianTimeReversal

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology BrownianFiltration
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

omit mΩ in
/-- Reflection at a positive barrier with an arbitrary lower terminal cut. -/
theorem reflect_hit_cut (j : J) {a c : ℝ} {T : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun t ↦ B j t ω)) (h0 : B j 0 ω ≤ a) (hca : c ≤ a) :
    (2*a-c < reflectAt B (cappedLevelHit (B j) a T ω) ω j T) ↔
      (∃ t ≤ T, a ≤ B j t ω) ∧ B j T ω < c := by
  rw [reflectAt, min_eq_right (cappedLevelHit_le (B j) a T ω)]
  by_cases hh : ∃ t ≤ T, a ≤ B j t ω
  · rw [cappedLevelHit_contact hc h0 hh]
    constructor
    · intro h
      exact ⟨hh, by linarith⟩
    · rintro ⟨_, h⟩
      linarith
  · rw [cappedLevelHit_eq_of_no_hit hc hh]
    have hT : B j T ω < a := lt_of_not_ge fun h ↦ hh ⟨T, le_rfl, h⟩
    constructor
    · intro h
      linarith
    · rintro ⟨h, _⟩
      exact (hh h).elim

/-- The reflected lower-endpoint portion has the second Gaussian tail.
The terminal cut may be negative. -/
theorem measure_hit_cut [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J)
    (hc : ∀ ω, Continuous (fun t ↦ B j t ω)) {a c : ℝ}
    (ha : 0 ≤ a) (hca : c ≤ a) (T : ℝ≥0) :
    μ {ω | (∃ t ≤ T, a ≤ B j t ω) ∧ B j T ω < c} =
      μ {ω | 2*a-c < B j T ω} := by
  let τ := cappedLevelHit (B j) a T
  have hτ := isStoppingTime_cappedLevelHit (hB.adapted j) hc a T
  have hm : AEMeasurable (fun ω ↦ reflectAt B (τ ω) ω j T) μ :=
    ((hB.aemeasurable_randomTime j
      (measurable_const.min (measurable_finiteTime hτ))).const_mul 2).sub
        (hB.measurable j T).aemeasurable
  have hmap := congrArg (fun ν : Measure ℝ ↦ ν (Ioi (2*a-c)))
    (hB.map_reflect_stopping_eval hτ j T)
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Ioi,
    Measure.map_apply (hB.measurable j T) measurableSet_Ioi] at hmap
  refine (measure_congr ?_).trans hmap
  filter_upwards [(hB.brownian j).hasLaw_eval 0 |>.ae_eq_const_of_gaussianReal] with ω hω
  exact propext (reflect_hit_cut j (hc ω) (hω ▸ ha) hca).symm

variable {W : ℝ≥0 → Ω → ℝ}

/-- The literal minimal reflection of Brownian motion from an arbitrary
nonnegative initial position. -/
def brownianStartEndpoint (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (a : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  floorReflection (ContinuousMap.const _ a + BrownianReversal.samplePath hc T ω)
    ⟨T, T.coe_nonneg, le_rfl⟩

omit [MeasurableSpace Ω] in
theorem brownianStartEndpoint_event (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (a b : ℝ) (T : ℝ≥0) (ω : Ω) :
    b ≤ brownianStartEndpoint hc a T ω ↔
      b-a ≤ W T ω ∨ ∃ t ≤ T, b ≤ BrownianReversal.reverse W T t ω := by
  let f := ContinuousMap.const _ a + BrownianReversal.samplePath hc T ω
  let e : HorizonTime (T : ℝ) := ⟨T, T.coe_nonneg, le_rfl⟩
  change b ≤ a + W T ω + floorRegulator f e ↔ _
  constructor
  · intro h
    obtain ⟨s, _, hs⟩ := floorRegulator_attained f e
    let u : ℝ≥0 := ⟨s, s.property.1⟩
    have hu : u ≤ T := s.property.2
    change floorRegulator f e = max (-(a+W u ω)) 0 at hs
    by_cases hp : 0 ≤ a+W u ω
    · left
      rw [hs, max_eq_right (neg_nonpos.mpr hp)] at h
      linarith
    · right
      refine ⟨T-u, tsub_le_self, ?_⟩
      rw [BrownianReversal.reverse, ite_eq_left (tsub_le_self : T-u ≤ T),
        tsub_tsub_cancel_of_le hu]
      rw [hs, max_eq_left (neg_nonneg.mpr (le_of_not_ge hp))] at h
      linarith
  · rintro (h | ⟨t, ht, h⟩)
    · linarith [(floorReflection_nonnegative f e).1]
    · let s : HorizonTime (T : ℝ) := ⟨((T-t : ℝ≥0) : ℝ), (T-t).coe_nonneg,
        by exact_mod_cast (tsub_le_self : T-t ≤ T)⟩
      have hr := (le_max_left (-(f s)) 0).trans (floorRegulator_ge f s e s.property.2)
      change -(a+W (T-t) ω) ≤ floorRegulator f e at hr
      rw [BrownianReversal.reverse, ite_eq_left ht] at h
      linarith

/-- Nonzero-start reflecting Brownian transition: the sum of the two
Gaussian tails, derived from the actual regulator, increment reversal and
reflection at the capped first hit. -/
theorem brownianStartEndpoint_tail [IsProbabilityMeasure μ]
    (hW : IsBrownianReal W μ) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (hm : ∀ t, Measurable (W t)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {T : ℝ≥0} (hT : T ≠ 0) :
    μ.real {ω | b ≤ brownianStartEndpoint hc a T ω} =
      (gaussianReal 0 T).real (Ici (b-a)) + (gaussianReal 0 T).real (Ici (b+a)) := by
  let R := BrownianReversal.reverse W T
  have hR := BrownianReversal.reverse_brownian hW T
  have hcR (ω : Ω) : Continuous (fun t ↦ R t ω) := by
    unfold R BrownianReversal.reverse
    apply Continuous.if_le (continuous_const.sub ((hc ω).comp (by fun_prop)))
      ((hc ω).sub continuous_const) continuous_id continuous_const
    intro t ht
    change t = T at ht
    subst t
    simp
  have hmR (t : ℝ≥0) : Measurable (R t) := by
    change Measurable (fun ω ↦ if t ≤ T then W T ω - W (T-t) ω else W t ω - W 0 ω)
    split_ifs with ht
    · exact (hm T).sub (hm (T-t))
    · exact (hm t).sub (hm 0)
  have hBR := BrownianFiltration.singleton_natural hR hmR
  have hcut := measure_hit_cut hBR () hcR hb (by linarith : b-a ≤ b) T
  have hevent : {ω | b ≤ brownianStartEndpoint hc a T ω} =ᵐ[μ]
      {ω | b-a ≤ R T ω} ∪ {ω | (∃ t ≤ T, b ≤ R t ω) ∧ R T ω < b-a} := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
    have he : R T ω = W T ω := by simp [R, BrownianReversal.reverse, hω]
    apply propext
    change (b ≤ brownianStartEndpoint hc a T ω) ↔
      ((b-a ≤ R T ω) ∨ ((∃ t ≤ T, b ≤ R t ω) ∧ R T ω < b-a))
    rw [brownianStartEndpoint_event, he]
    dsimp only [R]
    by_cases h : b-a ≤ W T ω
    · simp [h]
    · simp [h, lt_of_not_ge h]
  have hd : Disjoint {ω | b-a ≤ R T ω}
      {ω | (∃ t ≤ T, b ≤ R t ω) ∧ R T ω < b-a} := by
    exact disjoint_left.mpr fun _ h1 h2 ↦ (not_lt_of_ge h1) h2.2
  rw [measureReal_congr hevent, measureReal_union' hd
    (measurableSet_le measurable_const (hmR T))]
  have hL := hR.hasLaw_eval T
  rw [hL.measureReal_eq measurableSet_Ici]
  have hsecond := congrArg ENNReal.toReal hcut
  change μ.real {ω | (∃ t ≤ T, b ≤ R t ω) ∧ R T ω < b-a} =
    μ.real {ω | 2*b-(b-a) < R T ω} at hsecond
  rw [hsecond, hL.measureReal_eq measurableSet_Ioi]
  have : NullSingletonClass (gaussianReal 0 T) := nullSingletonClass_gaussianReal hT
  change (gaussianReal 0 T).real (Ici (b-a)) +
    (gaussianReal 0 T).real (Ioi (2*b-(b-a))) = _
  rw [measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 T))]
  rw [show 2*b-(b-a) = b+a by ring]

end
end MindFormal.A695LearningValue
