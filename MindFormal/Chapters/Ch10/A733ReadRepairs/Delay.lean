import MindFormal.Chapters.Ch10.A728ReadRepairs.Directions
import MindFormal.Chapters.Ch11.A728ReadRepairs.PageReplies
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! 06.17.9's activity delay on a constructed admitted mind's own run: the
familiar interview of the TR1.19 interview mind, where the agreeing reply's
complete target holds above its start and the heard item's holds below. -/

namespace MindFormal.A733ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces A728ReadRepairs
  CountableContinuationRepair
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {noise : ℝ} (hn : 0 < noise)

/-- The complete target of content `k` on the native run at time `s`: the
instance's normalized target of the actual state, input and focus mode. -/
def runTarget (s : ℝ≥0) (ω : Ω) (k : Fin 3) : ℝ :=
  normalizedTarget 1 (1 / 10) (assembledInputs (raceMind noise pageF pageBar).drift
    ((pageExperiment hB hnull hn 8 0).observed.input s ω ())
    ((pageExperiment hB hnull hn 8 0).observed.rawMode s ω ())
    ((pageExperiment hB hnull hn 8 0).observed.path () s ω)) k

/-- The run's activity of content `k` at time `s`. -/
def runActivity (s : ℝ≥0) (ω : Ω) (k : Fin 3) : ℝ :=
  mindActivity ((pageExperiment hB hnull hn 8 0).observed.path () s ω) k

/-- The delay event: through the read window the agreeing reply's target
stays above the bar and its start, the heard item's stays at zero below its
start; reading the reply later raises it from below the bar to above it,
and reading the item later lowers it from above the bar to below it. -/
def delayEvent : Set Ω :=
  {ω | (∀ s : ℝ≥0, s ≤ 1 → 1 / 5 < runTarget hB hnull hn s ω 0 ∧
      runTarget hB hnull hn s ω 2 = 0) ∧
    runActivity hB hnull hn 0 ω 0 = 0 ∧ 1 / 5 < runActivity hB hnull hn 1 ω 0 ∧
    runActivity hB hnull hn 0 ω 2 = 1 / 2 ∧ runActivity hB hnull hn 1 ω 2 < 1 / 5}

/-- Activity delay helps a thought whose own target holds above its start
and hurts one whose own target holds below it, on the same native run. -/
theorem delay_native : 1 - pagePrice noise ≤ μ.real (delayEvent hB hnull hn) := by
  obtain ⟨good, _, hp, hg⟩ := page_event hB hnull hn (w₀ := 8) (w₁ := 0)
    (by norm_num [abs_of_pos]) (by norm_num)
  refine mass_lower hp fun ω hω ↦ ?_
  obtain ⟨G⟩ := hg ω hω
  have htarget (s : ℝ≥0) (k : Fin 3) :
      G.realization.path.target k (s : ℝ) = runTarget hB hnull hn s ω k := by
    have hdata := G.realization.data
    change G.realization.path.data = (raceMind noise pageF pageBar).drift at hdata
    unfold SharpPath.target runTarget
    rw [hdata, G.realization.input, G.realization.mode, G.realization.state,
      Real.toNNReal_coe,
      show (raceMind noise pageF pageBar).drift.activity.σ = 1 from
        (race_activity noise pageF pageBar).2.1,
      show (raceMind noise pageF pageBar).drift.activity.g = 1 / 10 from
        (race_activity noise pageF pageBar).2.2]
  have hact (s : ℝ≥0) (k : Fin 3) :
      mindActivity (G.realization.path.state (s : ℝ)) k = runActivity hB hnull hn s ω k := by
    rw [G.realization.state, Real.toNNReal_coe]
    rfl
  have hs0 := page_start G
  refine ⟨fun s hs ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hsI : (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨s.coe_nonneg, by exact_mod_cast hs⟩
    have he := (abs_le.mp (page_target_error G (s : ℝ) hsI 0)).1
    have hr := (familiar_reference hsI).2.1
    rw [htarget] at he
    linarith
  · have hsI : (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨s.coe_nonneg, by exact_mod_cast hs⟩
    rw [← htarget]
    exact page_item_target G (s : ℝ) hsI
  · unfold runActivity
    rw [hs0, pageStart_activity]
    rfl
  · have hl := page_lower G 0 (by decide) (c := 49 / 100)
      (fun s hs ↦ (familiar_reference hs).2.1)
    have h1 : mindActivity (G.realization.path.state ((1 : ℝ≥0) : ℝ)) 0 =
        runActivity hB hnull hn 1 ω 0 := hact 1 0
    rw [NNReal.coe_one] at h1
    rw [← h1]
    have := A728ReadRepairs.small_sum
    norm_num [raceSmall] at this
    linarith
  · unfold runActivity
    rw [hs0, pageStart_activity]
    rfl
  · have hi := (abs_le.mp (page_item_activity G 1 ⟨zero_le_one, le_rfl⟩)).2
    have h1 : mindActivity (G.realization.path.state ((1 : ℝ≥0) : ℝ)) 2 =
        runActivity hB hnull hn 1 ω 2 := hact 1 2
    rw [NNReal.coe_one] at h1
    rw [← h1]
    have he := exp_neg_one_bounds.2
    unfold pageY at hi
    linarith

/-- 06.17.9; L733. The exact bill, for any admitted mind or complete native
experiment: II's write sign criterion (LG1.2), the gain's multiplication of
the whole relation write, the strict focus-drive increment with its pool,
share and incoming-row changes, every III coordinate with its own rate and
residual vector, value-magnitude drive monotonicity with independently
oriented reads, and the strict-past causal return of actual acts. No part
has a universal beneficial direction, each shown helping in one case and
hurting in another. Activity delay, on the admitted TR1.19 interview mind's
own native run (familiar preparation, any completed ground, every positive
noise; event probability at least `1 - price(noise)`): the agreeing reply's
complete target stays above 1/5 and above its start 0, and reading it at
time one instead of zero lifts it from 0 to above 1/5; on the same run the
heard item's complete target stays 0, below its start 1/2, and reading it
later lowers it from 1/2 to below 1/5. On the admitted live family of
06.17.10, for every parameter choice, with content 0 the conclusion and 1
its cue or rival: II's cue-to-conclusion write is positive at a fresh link
and negative above the cue's presence, a larger gain enlarging either; a
larger value magnitude, a focus, and an act's returned input each raise the
conclusion's complete target when on the conclusion and lower it when on
the rival, with a one-act history for each return. Supplied steps: none. -/
@[clause "06.17" 9]
theorem result_06_17_9_L733 :
    (type_of% @A695LogicPaper.native_retrieval_write_sign) ∧
    (type_of% @gain_write_change) ∧
    (type_of% @A695LogicPaper.native_attention_pulse_change) ∧
    (type_of% @A695LogicPaper.native_value_dependences) ∧
    (type_of% @A695LogicPaper.native_temporal_dependences) ∧
    (type_of% @pool_share_change) ∧
    (type_of% @raceMind_admitted) ∧
    (type_of% @delay_native) ∧
    (type_of% @A695LogicPaper.Live.live_admission) ∧
    (type_of% @learning_both_ways) ∧
    (type_of% @value_both_ways) ∧
    (type_of% @focus_both_ways) ∧
    (type_of% @return_both_ways) :=
  ⟨@A695LogicPaper.native_retrieval_write_sign, @gain_write_change,
    @A695LogicPaper.native_attention_pulse_change, @A695LogicPaper.native_value_dependences,
    @A695LogicPaper.native_temporal_dependences, @pool_share_change, @raceMind_admitted,
    @delay_native, @A695LogicPaper.Live.live_admission, @learning_both_ways, @value_both_ways,
    @focus_both_ways, @return_both_ways⟩

end
end MindFormal.A733ReadRepairs
