import MindFormal.Example.A695LearningValue.NeutralNoiseInputs
import MindFormal.Example.A695LearningValue.LargeReadHorizon
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.AttentionHistories
noncomputable section
open Set MeasureTheory Filter ValueWitnesses.NeutralFocus Asymptotics
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

private theorem start_le_one : (Neutral.pairStart:ℝ) ≤ 1 :=
  Neutral.pairStart_bound.trans (by norm_num)

private theorem start_nonzero (winner : Fin 2) : Neutral.pairStart=0 → winner=0 :=
  fun hz ↦ False.elim ((ne_of_gt Neutral.pairStart_pos) hz)

/-- Conclusions about H8a's two complete native reference histories.
The independent state preparation is the source's activity swap. -/
structure SmallReferences (eps : ℝ) : Prop where
  admission : InstanceAdmission (ValueWitnesses.NeutralFocus.mind eps)
  common_input : (Neutral.R eps 0 Neutral.pairStart).input =
    (Neutral.R eps 1 Neutral.pairStart).input
  start : ∀ winner, (Neutral.R eps winner Neutral.pairStart).start =
    initial winner Neutral.pairStart
  zero_bank : ∀ winner i, Neutral.v eps winner Neutral.pairStart i 0 = 0
  records : ∀ winner (H : ℝ≥0) m,
    (((Neutral.R eps winner Neutral.pairStart).native H true).search m).event =
      if (m:ℝ)*3 ≤ H then some ((m:ℝ)*3,winner) else none
  expansion : ∀ winner,
    (fun t ↦ Neutral.contrast eps winner (1-winner) Neutral.pairStart t-
      (1/4000000)*t^2) =O[𝓝[≥] (0:ℝ)] (fun t ↦ t^3)
  gap : 1/100000000 < Neutral.pairDelta eps ∧
    Neutral.pairDelta eps < 2001/100000000
  limits :
    Tendsto (Neutral.v eps 0 Neutral.pairStart 0) atTop (𝓝 (5+Neutral.pairDelta eps/2)) ∧
    Tendsto (Neutral.v eps 0 Neutral.pairStart 1) atTop (𝓝 (5-Neutral.pairDelta eps/2)) ∧
    Tendsto (Neutral.v eps 1 Neutral.pairStart 0) atTop (𝓝 (5-Neutral.pairDelta eps/2)) ∧
    Tendsto (Neutral.v eps 1 Neutral.pairStart 1) atTop (𝓝 (5+Neutral.pairDelta eps/2))
  non_identification :
    ¬ ∃ selector : (ℝ → Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ∀ winner i, Tendsto (Neutral.v eps winner Neutral.pairStart i) atTop
        (𝓝 (selector (Neutral.R eps winner Neutral.pairStart).input
          (fun j ↦ Neutral.v eps winner Neutral.pairStart j 0) i))

private theorem small_references (eps : ℝ) (heps : 0 < eps) : SmallReferences eps where
  admission := ValueWitnesses.NeutralFocus.admitted heps
  common_input := reference_pair_same_input eps Neutral.pairStart
  start := fun _ ↦ rfl
  zero_bank := fun winner i ↦ Neutral.initial_v eps winner Neutral.pairStart i
  records := fun winner H m ↦ Neutral.focus_record eps winner Neutral.pairStart
    start_le_one (start_nonzero winner) H m
  expansion := Neutral.pair_expansion eps
  gap := Neutral.pairDelta_bounds eps
  limits := Neutral.pair_limits eps
  non_identification := Neutral.no_reduced_selector eps

/-- H8b--c retain I, both II writers, all III credit and D4. The early
zero coordinate, plateau, scalar identity and post-switch movement are
derived conclusions, rather than an assigned presence schedule. -/
structure LargeReferences (eps : ℝ) : Prop where
  admission : InstanceAdmission (Large.mind eps)
  common_input : (Large.R eps 0 Neutral.pairStart).input =
    (Large.R eps 1 Neutral.pairStart).input
  input : ∀ winner t, (Large.R eps winner Neutral.pairStart).input t = Large.input t
  delivery : ∀ t b, (Large.mind eps).drift.reward (Large.input t) b = 1
  start : ∀ winner, (Large.R eps winner Neutral.pairStart).start =
    initial winner Neutral.pairStart
  zero_bank : ∀ winner i, Large.v eps winner Neutral.pairStart i 0 = 0
  records : ∀ winner (H : ℝ≥0) m,
    (((Large.R eps winner Neutral.pairStart).native H true).search m).event =
      if (m:ℝ)*Large.releaseTime ≤ H then some ((m:ℝ)*Large.releaseTime,winner) else none
  unfocused : ∀ winner other, other ≠ winner → ∀ t,
    0 ≤ t → t ≤ Large.switchTime →
      Large.x eps winner Neutral.pairStart other t = 0 ∧
      Large.r eps winner Neutral.pairStart other t = 0 ∧
      Large.v eps winner Neutral.pairStart other t = 0
  relation_box : ∀ winner t, 0 ≤ t → ∀ i j,
    |Large.w eps winner Neutral.pairStart i j t| ≤ 2
  winner_plateau : ∀ winner t, 2 ≤ t →
    cap (Large.r eps winner Neutral.pairStart winner t) = 1/10
  plateau : ∀ winner t, Large.settledAt ≤ t → ∀ i,
    cap (Large.r eps winner Neutral.pairStart i t) = 1/10
  early_value : ∀ winner, 0 ≤ Large.v eps winner Neutral.pairStart winner 2 ∧
    Large.v eps winner Neutral.pairStart winner 2 < 2001/100000000
  switch : ∀ winner other, other ≠ winner →
    Large.v eps winner Neutral.pairStart winner Large.switchTime =
      5+Large.v eps winner Neutral.pairStart winner 2/2 ∧
    Large.v eps winner Neutral.pairStart other Large.switchTime = 0
  transition : ∀ winner other, other ≠ winner → ∀ t,
    Large.switchTime ≤ t → t ≤ Large.settledAt → ∀ i,
    |Large.v eps winner Neutral.pairStart i t-
      Large.v eps winner Neutral.pairStart i Large.switchTime| ≤ 161/250000
  gap : 499/100 < Large.largeDelta eps ∧ Large.largeDelta eps < 501/100
  preserved : ∀ winner other t, Large.settledAt ≤ t →
    Large.contrast eps winner other Neutral.pairStart t =
      Large.contrast eps winner other Neutral.pairStart Large.settledAt
  sum : ∀ winner t, Large.settledAt ≤ t →
    Large.bankSum eps winner Neutral.pairStart t =
      10+(Large.bankSum eps winner Neutral.pairStart Large.settledAt-10)*
        Real.exp (-(t-Large.settledAt)/500000)
  limits :
    Tendsto (Large.v eps 0 Neutral.pairStart 0) atTop (𝓝 (5+Large.largeDelta eps/2)) ∧
    Tendsto (Large.v eps 0 Neutral.pairStart 1) atTop (𝓝 (5-Large.largeDelta eps/2)) ∧
    Tendsto (Large.v eps 1 Neutral.pairStart 0) atTop (𝓝 (5-Large.largeDelta eps/2)) ∧
    Tendsto (Large.v eps 1 Neutral.pairStart 1) atTop (𝓝 (5+Large.largeDelta eps/2))
  size : |(5+Large.largeDelta eps/2)-15/2| < 1/200 ∧
    |(5-Large.largeDelta eps/2)-5/2| < 1/200 ∧ 499/100 < Large.largeDelta eps ∧
      (3/5)*(5+Large.largeDelta eps/2) < Large.largeDelta eps

private theorem large_references (eps : ℝ) (heps : 0 < eps) : LargeReferences eps where
  admission := Large.admitted heps
  common_input := rfl
  input := fun winner t ↦ Large.R_input eps winner Neutral.pairStart t
  delivery := Large.reward_one eps
  start := fun _ ↦ rfl
  zero_bank := fun winner i ↦ Large.initial_v eps winner Neutral.pairStart i
  records := fun winner H m ↦ Large.focus_record eps winner Neutral.pairStart
    start_le_one (start_nonzero winner) H m
  unfocused := by
    intro winner other hne t ht htS
    exact ⟨Large.other_activity_zero eps winner Neutral.pairStart start_le_one
      (start_nonzero winner) other hne ht htS,
      Large.other_trace_zero eps winner Neutral.pairStart start_le_one
        (start_nonzero winner) other hne ht htS,
      Large.other_value_zero eps winner Neutral.pairStart start_le_one
        (start_nonzero winner) other hne ht htS⟩
  relation_box := fun winner _ ht ↦ Large.w_global eps winner Neutral.pairStart start_le_one ht
  winner_plateau := fun winner _ ht ↦ (Large.winner_saturated eps winner Neutral.pairStart
    start_le_one (start_nonzero winner) ht).1
  plateau := fun winner _ ht i ↦ Large.cap_settled eps winner Neutral.pairStart start_le_one ht i
  early_value := fun winner ↦ Large.initial_value_window eps winner Neutral.pairStart
    start_le_one winner
  switch := fun winner other hne ↦ Large.at_switch eps winner Neutral.pairStart
    start_le_one (start_nonzero winner) other hne
  transition := fun winner other hne _ ht ht2 i ↦ Large.post_move eps winner Neutral.pairStart
    start_le_one (start_nonzero winner) other hne ht ht2 i
  gap := Large.largeDelta_bounds eps
  preserved := fun winner other _ ht ↦ Large.contrast_settled eps winner other
    Neutral.pairStart start_le_one ht
  sum := fun winner _ ht ↦ Large.bankSum_solution eps winner Neutral.pairStart start_le_one ht
  limits := Large.pair_limits eps
  size := Large.limit_coordinates eps

variable {Ω : Type*} [MeasurableSpace Ω]

def SmallFiniteSeparation (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) : Prop :=
  ∀ εmax : ℝ, 0 < εmax → ∃ eps : ℝ, ∃ heps : 0 < eps, eps < εmax ∧
    1-Neutral.finiteFailure ≤ G.μ.real {ω | 0 < Neutral.actualContrast eps heps 0 G hG ω} ∧
    1-Neutral.finiteFailure ≤ G.μ.real {ω | Neutral.actualContrast eps heps 1 G hG ω < 0} ∧
    G.μ.map (Neutral.actualContrast eps heps 0 G hG) ≠
      G.μ.map (Neutral.actualContrast eps heps 1 G hG)

/-- The complete joint finite event in H8c, including actual complete
input agreement and both original-ground construction events. -/
def LargeFiniteRead (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (eps : ℝ) (heps : 0 < eps) (H : ℝ≥0) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ 1-2*Neutral.finiteFailure ≤ G.μ.real good ∧
    ∀ ω ∈ good,
      (Large.noiseData eps heps 0 Neutral.pairStart G hG).Good ω ∧
      (Large.noiseData eps heps 1 Neutral.pairStart G hG).Good ω ∧
      (Large.actual eps heps 0 Neutral.pairStart G hG ω).input =
        (Large.actual eps heps 1 Neutral.pairStart G hG ω).input ∧
      ∀ i : Fin 2,
        |Large.actualBank eps heps 0 G hG H ω i-Large.limitBank 1 0 1 Neutral.pairStart i| <
          1/10 ∧
        |Large.actualBank eps heps 1 G hG H ω i-Large.limitBank 1 1 0 Neutral.pairStart i| <
          1/10 ∧
        47/10 < |Large.actualBank eps heps 0 G hG H ω i-Large.actualBank eps heps 1 G hG H ω i|

def LargeFiniteSeparation (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) : Prop :=
  (∀ εmax : ℝ, 0 < εmax → ∃ eps : ℝ, ∃ heps : 0 < eps, eps < εmax ∧
    LargeFiniteRead G hG eps heps Large.readHorizon) ∧
  (∀ (eps : ℝ) (heps : 0 < eps) (H : ℝ≥0) (δ : ℝ),
    0 < δ → δ ≤ 2/25 → Large.settledAt ≤ H →
    δ+Large.tailError 1 0 Neutral.pairStart H < 1/10 →
    eps ≤ Large.pairAmplitudeLimit H δ → LargeFiniteRead G hG eps heps H)

/-- P: the source's fixed small and large two-content instance families,
on any supplied original finite independent completed Brownian ground.
C: complete native H8a--c histories, their exact inputs and zero banks,
Taylor and scalar identities, native release records, opposite reference
limits, and actual finite positive-noise separation. All witness records,
presences, writer bounds and probability events are derived. The large
finite read has an explicit qualifying horizon as well as the printed
conditional tail criterion. No infinite-time noisy settling is asserted. -/
@[clause "13.14" 5]
theorem result_13_14_5_L698 (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (∀ eps : ℝ, 0 < eps → SmallReferences eps ∧ LargeReferences eps) ∧
    (∀ (eps : ℝ) (heps : 0 < eps),
      ∀ᵐ ω ∂G.μ, (Neutral.actual eps heps 0 Neutral.pairStart G hG ω).input =
        (Neutral.actual eps heps 1 Neutral.pairStart G hG ω).input) ∧
    (∀ (eps : ℝ) (heps : 0 < eps) winner ω i,
      mindValue ((Neutral.actual eps heps winner Neutral.pairStart G hG ω).state 0) i 0 () = 0 ∧
      mindValue ((Large.actual eps heps winner Neutral.pairStart G hG ω).state 0) i 0 () = 0) ∧
    Neutral.finiteFailure < 1/4 ∧ SmallFiniteSeparation G hG ∧ LargeFiniteSeparation G hG := by
  refine ⟨(fun eps heps ↦ ⟨small_references eps heps,large_references eps heps⟩),
    (fun eps heps ↦ Neutral.actual_pair_inputs eps heps G hG),?_,
    Neutral.finiteFailure_small,?_,?_⟩
  · intro eps heps winner ω i
    refine ⟨Neutral.actual_initial_bank eps heps winner G hG ω i,?_⟩
    rw [physicalGlobal_state_zero]
    rfl
  · intro εmax hmax
    exact Neutral.arbitrarily_small_opposite_laws G hG hmax
  · constructor
    · intro εmax hmax
      exact Large.arbitrarily_small_read G hG hmax
    · intro eps heps H δ hδ hs hH ht he
      exact Large.finite_pair eps heps H G hG hδ hs hH ht he

end
end MindFormal.A695LearningValue.AttentionHistories
