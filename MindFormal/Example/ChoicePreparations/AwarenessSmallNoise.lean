import MindFormal.Example.ChoicePreparations.AwarenessBound

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem hitProbability_le_two (H : ℝ≥0) : hitProbability H ≤ 2 := by
  unfold hitProbability
  linarith [cdf_nonneg (gaussianReal 0 1) (1 / Real.sqrt (2 * H))]

theorem log_ratio_pos {H : ℝ≥0} (hH : 0 < H) :
    0 < Real.log (4 / hitProbability H) := by
  apply Real.log_pos
  rw [lt_div_iff₀ (hitProbability_pos hH)]
  linarith [hitProbability_le_two H]

/-- The explicit strict activity-noise ceiling in equation (13). -/
def epsilonCeiling (H : ℝ≥0) : ℝ :=
  gap H / Real.sqrt (8 * H * Real.log (4 / hitProbability H))

theorem epsilonCeiling_pos {H : ℝ≥0} (hH : 0 < H) : 0 < epsilonCeiling H := by
  exact div_pos (gap_pos H) (Real.sqrt_pos.mpr
    (mul_pos (mul_pos (by norm_num) hH) (log_ratio_pos hH)))

/-- Equation (13) strictly pays the complete maximal-inequality bill. -/
theorem small_noise_positive {H : ℝ≥0} (hH : 0 < H) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ε < epsilonCeiling H) :
    0 < hitProbability H - 4 * Real.exp (-(gap H)^2 / (8 * ε^2 * H)) := by
  have hp := hitProbability_pos hH
  have hl := log_ratio_pos hH
  have ha : 0 < 8 * (H : ℝ) * Real.log (4 / hitProbability H) := by positivity
  have hs := Real.sqrt_pos.mpr ha
  have hmul : ε * Real.sqrt (8 * H * Real.log (4 / hitProbability H)) < gap H :=
    (lt_div_iff₀ hs).mp hsmall
  have hsq : ε^2 * (8 * H * Real.log (4 / hitProbability H)) < (gap H)^2 := by
    have hh := sq_lt_sq₀ (mul_pos hε hs).le (gap_pos H).le |>.mpr hmul
    rwa [mul_pow, Real.sq_sqrt ha.le] at hh
  have hd : 0 < 8 * ε^2 * (H : ℝ) := by positivity
  have hexp : -(gap H)^2 / (8 * ε^2 * H) < -Real.log (4 / hitProbability H) := by
    rw [div_lt_iff₀ hd]
    nlinarith
  have he := Real.exp_lt_exp.mpr hexp
  have hx : Real.exp (-Real.log (4 / hitProbability H)) = hitProbability H / 4 := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hp)]
    field_simp
  rw [hx] at he
  linarith

/-- The strict printed epsilon condition makes the probability of a
native action with no awareness through H strictly positive. -/
theorem positive_joint_probability (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {H : ℝ≥0} (hH : 0 < H)
    (hsmall : ε < epsilonCeiling H) :
    0 < G.μ.real
      ({z | ∃ t, (experiment ε hε G hG H).supportRecord H false 0 z = (t, Sum.inl 0)} \
        awarenessEvent (experiment ε hε G hG H) H) := by
  exact (small_noise_positive hH hε hsmall).trans_le
    ((le_max_right _ _).trans (joint_probability ε hε G hG hH).1)

/-- The normally reflected native counterexample is nonempty at every
positive finite deadline. All its required innovations stay positive. -/
theorem awareness_unnecessary (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {H : ℝ≥0} (hH : 0 < H) :
    ∃ ε : ℝ, ∃ hε : 0 < ε,
      0 < G.μ.real
        ({z | ∃ t, (experiment ε hε G hG H).supportRecord H false 0 z = (t, Sum.inl 0)} \
          awarenessEvent (experiment ε hε G hG H) H) := by
  have hc := epsilonCeiling_pos hH
  refine ⟨epsilonCeiling H / 2, by positivity,
    positive_joint_probability _ (by positivity) G hG hH ?_⟩
  linarith

/-- The exact joint probability as a function of activity loading.
Its harmless total extension at nonpositive values is never used by a run. -/
def jointProbability (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (ε : ℝ) : ℝ :=
  if hε : 0 < ε then
    G.μ.real
      ({z | ∃ t, (experiment ε hε G hG H).supportRecord H false 0 z = (t, Sum.inl 0)} \
        awarenessEvent (experiment ε hε G hG H) H)
  else hitProbability H

/-- The source's exponential awareness bill vanishes through positive
activity loadings, with the deadline fixed and positive. -/
theorem awareness_bill_limit {H : ℝ≥0} (hH : 0 < H) :
    Tendsto (fun ε : ℝ ↦ 4 * Real.exp (-(gap H)^2 / (8 * ε^2 * H)))
      (𝓝[>] 0) (𝓝 0) := by
  have hden : Tendsto (fun ε : ℝ ↦ 8 * ε^2 * (H : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun ε : ℝ ↦ 8 * ε^2 * (H : ℝ)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have : 0 < ε := hε
      change 0 < 8 * ε^2 * (H : ℝ)
      positivity
  have hi := (tendsto_inv_nhdsGT_zero.comp hden).const_mul_atTop_of_neg
    (neg_neg_of_pos (pow_pos (gap_pos H) 2))
  have he := (Real.tendsto_exp_atBot.comp hi).const_mul 4
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using he

/-- Equation (14): the actual joint probability converges to the exact
native action hitting probability. The proof squeezes the same-event
subtraction bound and uses no action/activity independence. -/
theorem joint_probability_limit (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {H : ℝ≥0} (hH : 0 < H) :
    Tendsto (jointProbability G hG H) (𝓝[>] 0) (𝓝 (hitProbability H)) := by
  have hl := (awareness_bill_limit hH).const_sub (hitProbability H)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hp : 0 < ε := hε
    simp only [jointProbability, dite_eq_left hp]
    exact (le_max_right _ _).trans (joint_probability ε hp G hG hH).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hp : 0 < ε := hε
    simp only [jointProbability, dite_eq_left hp]
    exact (joint_probability ε hp G hG hH).2

end
end MindFormal.ChoicePreparations.Awareness
