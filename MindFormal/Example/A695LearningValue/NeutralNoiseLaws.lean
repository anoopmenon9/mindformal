import MindFormal.Example.A695LearningValue.NeutralNoiseEvent

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ProbabilityTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def contrastTolerance : ℝ := 1 / 1000000000

theorem contrastTolerance_pos : 0 < contrastTolerance := by
  norm_num [contrastTolerance]

def pairAmplitudeLimit : ℝ :=
  min (smallAmplitude 0 pairStart contrastTolerance)
    (smallAmplitude 1 pairStart contrastTolerance)

theorem pairAmplitudeLimit_pos : 0 < pairAmplitudeLimit :=
  lt_min (smallAmplitude_pos _ _ contrastTolerance_pos)
    (smallAmplitude_pos _ _ contrastTolerance_pos)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem opposite_sign_events (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (hsmall : eps ≤ pairAmplitudeLimit) :
    1-finiteFailure ≤ G.μ.real {ω | 0 < actualContrast eps heps 0 G hG ω} ∧
    1-finiteFailure ≤ G.μ.real {ω | actualContrast eps heps 1 G hG ω < 0} := by
  let : IsProbabilityMeasure G.μ := G.probability
  have hs0 := hsmall.trans (min_le_left _ _)
  have hs1 := hsmall.trans (min_le_right _ _)
  obtain ⟨g0,_,hm0,h0⟩ := finite_event eps heps 0 pairStart G hG
    (fun _ ↦ rfl) contrastTolerance contrastTolerance_pos hs0
  obtain ⟨g1,_,hm1,h1⟩ := finite_event eps heps 1 pairStart G hG
    (fun hz ↦ False.elim ((ne_of_gt pairStart_pos) hz))
    contrastTolerance contrastTolerance_pos hs1
  constructor
  · apply hm0.trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    have hh := state_contrast_error eps heps 0 G hG ω
      (h0 ω hω 2 (by norm_num))
    have hp := (pair_gap 1).1
    change 1/100000000 < v 1 0 pairStart 0 2-v 1 0 pairStart 1 2 at hp
    have hl := (abs_lt.mp hh).1
    dsimp [contrastTolerance] at hl
    change 0 < actualContrast eps heps 0 G hG ω
    linarith
  · apply hm1.trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    have hh := state_contrast_error eps heps 1 G hG ω
      (h1 ω hω 2 (by norm_num))
    have hp := (pair_gap 1).2.2.1
    change 1/100000000 < v 1 1 pairStart 1 2-v 1 1 pairStart 0 2 at hp
    have hu := (abs_lt.mp hh).2
    dsimp [contrastTolerance] at hu
    change actualContrast eps heps 1 G hG ω < 0
    linarith

/-- Different laws of an actual finite-time observable, on the same original
Brownian probability space. This does not assert convergence of noisy banks. -/
theorem opposite_contrast_laws (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (hsmall : eps ≤ pairAmplitudeLimit) :
    G.μ.map (actualContrast eps heps 0 G hG) ≠
      G.μ.map (actualContrast eps heps 1 G hG) := by
  let : IsProbabilityMeasure G.μ := G.probability
  have hm0 := actualContrast_measurable eps heps 0 G hG
  have hm1 := actualContrast_measurable eps heps 1 G hG
  have hp := opposite_sign_events eps heps G hG hsmall
  intro he
  have he' := congrArg (fun μ : Measure ℝ ↦ μ (Ioi 0)) he
  rw [Measure.map_apply hm0 measurableSet_Ioi,
    Measure.map_apply hm1 measurableSet_Ioi] at he'
  have her := congrArg ENNReal.toReal he'
  change G.μ.real {ω | 0 < actualContrast eps heps 0 G hG ω} =
    G.μ.real {ω | 0 < actualContrast eps heps 1 G hG ω} at her
  have hd : Disjoint {ω | 0 < actualContrast eps heps 1 G hG ω}
      {ω | actualContrast eps heps 1 G hG ω < 0} := by
    apply Set.disjoint_left.mpr
    intro ω hpos hneg
    change 0 < actualContrast eps heps 1 G hG ω at hpos
    change actualContrast eps heps 1 G hG ω < 0 at hneg
    linarith
  have hn : MeasurableSet {ω | actualContrast eps heps 1 G hG ω < 0} :=
    measurableSet_lt hm1 measurable_const
  have hb : G.μ.real {ω | 0 < actualContrast eps heps 1 G hG ω} +
      G.μ.real {ω | actualContrast eps heps 1 G hG ω < 0} ≤ 1 := by
    rw [← measureReal_union hd hn]
    exact measureReal_le_one
  rw [her] at hp
  linarith [finiteFailure_small]

theorem arbitrarily_small_opposite_laws (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {εmax : ℝ} (hmax : 0 < εmax) :
    ∃ eps : ℝ, ∃ heps : 0 < eps, eps < εmax ∧
      1-finiteFailure ≤ G.μ.real {ω | 0 < actualContrast eps heps 0 G hG ω} ∧
      1-finiteFailure ≤ G.μ.real {ω | actualContrast eps heps 1 G hG ω < 0} ∧
      G.μ.map (actualContrast eps heps 0 G hG) ≠
        G.μ.map (actualContrast eps heps 1 G hG) := by
  let eps := min εmax pairAmplitudeLimit / 2
  have heps : 0 < eps := div_pos (lt_min hmax pairAmplitudeLimit_pos) (by norm_num)
  have hs : eps ≤ pairAmplitudeLimit := by
    dsimp [eps]
    linarith [min_le_right εmax pairAmplitudeLimit,pairAmplitudeLimit_pos]
  refine ⟨eps,heps,?_,(opposite_sign_events eps heps G hG hs).1,
    (opposite_sign_events eps heps G hG hs).2,opposite_contrast_laws eps heps G hG hs⟩
  dsimp [eps]
  linarith [min_le_left εmax pairAmplitudeLimit]

end
end MindFormal.A695LearningValue.Neutral
