import MindFormal.Example.A923ListPreparation.PrintedList

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 05.24's experiment with the print's world: in pair second `j` the world
puts any input `display j p` on any sensed contents (the word and its
assigned numeral are both world inputs), then the unchanged free prompt, plus
the actual causal consequences of earlier answers. No split of the sensed
contents into word and numeral parts is asked. The printed preparation, the
read contracts and (24.4)–(24.5) are as in `A923ListPreparation`. -/
namespace MindFormal.A937ListDisplay
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
  A897RecallCompletion A923ListPreparation
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Twelve equal one-second pair displays, pair `j` showing word `j` with
its assigned numeral as the input `display j (assigned j)`, then the free
prompt on the same run. -/
def pairDisplayInput (display : Fin 12 → Fin 12 → GroupInput A N)
    (prompt : GroupInput A N) (assigned : Equiv.Perm (Fin 12)) (t : ℝ≥0) : GroupInput A N :=
  if t < 12 then ∑ j : Fin 12,
    if t ∈ Ico (displayStart j) (displayEnd j) then display j (assigned j) else 0
  else if t < 32 then prompt else 0

/-- The examiner's protocol: the pair displays and the unchanged free prompt,
plus a reaction to the actual strict action past that is zero before any
answer. -/
structure PairDisplayProtocol (display : Fin 12 → Fin 12 → GroupInput A N)
    (prompt : GroupInput A N) (assigned : Ω → Equiv.Perm (Fin 12)) where
  reaction : ℝ≥0 → ((a : A) → FiniteActionHistory (Fin (N a))) → Ω → GroupInput A N
  no_answer : ∀ t history ω,
    (∀ a k, (history a).val k = emptyActionSlot (Fin (N a))) → reaction t history ω = 0
  causal : ∀ (t : ℝ≥0) history other ω,
    (∀ a, actionPast t (history a) = actionPast t (other a)) →
      reaction t history ω = reaction t other ω
  receipts : ∀ t : ℝ≥0, t < 32 → ∀ history ω,
    E.receipts.emit t history ω =
      pairDisplayInput display prompt (assigned ω) t + reaction t history ω

/-- 05.24's printed experiment and preparation for the word list `word`,
with the world's pair-second input any `display j p`. Every other field is
`PrintedListPreparation`'s: `O = x`, `k(δ) = δ`, list words are action
contents, fixed preparation strata `D j`, comparison inputs `B_j`, one credit
scale `K`, balanced assignment independent of `Z_j` with CDF `F_j` and
density bound `L_j`, a good event of conditional probability at least
`1 - ε` under every assignment, and the printed preparation of every
position on it. -/
structure DisplayListPreparation (a : A) (word : Fin 12 → Fin (N a)) where
  assigned : Ω → Equiv.Perm (Fin 12)
  display : Fin 12 → Fin 12 → GroupInput A N
  prompt : GroupInput A N
  protocol : PairDisplayProtocol E display prompt assigned
  word_distinct : Function.Injective word
  output_activity : ∀ z, (E.observed.member a).reads.output z = z.val.1
  response_identity : ∀ δ, (E.observed.member a).drift.response δ = δ
  enabled : ∀ j, (E.observed.member a).reads.outputs (word j) = true
  D : Fin 12 → ListPhaseModel
  activity_rate : ∀ j, (D j).ν = (E.observed.member a).activity.ν
  action_bar : ∀ j, (D j).w = (E.observed.member a).reads.actionBar
  remaining : Fin 12 → Ω → ℝ
  K : ℝ
  start : Fin 12 → Ω → ℝ
  finish : Fin 12 → Ω → ℝ≥0
  F : Fin 12 → ℝ → ℝ
  L : Fin 12 → ℝ
  ε : ℝ
  G : Set Ω
  measurable_good : MeasurableSet G
  measurable_assignment : ∀ j, Measurable (fun ω ↦ assigned ω j)
  independent : ∀ j, IndepFun (fun ω ↦ (D j).Z (remaining j ω)) (fun ω ↦ assigned ω j) μ
  cdf : ∀ j x, μ.real {ω | (D j).Z (remaining j ω) ≤ x} = F j x
  balanced : ∀ j p, μ.real (assignmentFibre assigned j p) = 1 / 12
  good : ∀ j p, 1 - ε ≤ μ.real (G ∩ assignmentFibre assigned j p) /
    μ.real (assignmentFibre assigned j p)
  density : ∀ j u v, |F j u - F j v| ≤ L j * |u - v|
  printed : ∀ᵐ ω ∂μ, ω ∈ G → ∀ j, Nonempty (PrintedPhase E a (word j) (D j)
    (remaining j ω) K ((assigned ω j).val + 1) (start j ω) (finish j ω) ω)

/-- The comparison recall proportion (24.5): `R̄(p) = (1/12) Σ_j F_j(K p)`. -/
def DisplayListPreparation.comparison {a : A} {word : Fin 12 → Fin (N a)}
    (P : DisplayListPreparation E a word) (p : Fin 12) : ℝ :=
  twelveMean (fun j ↦ P.F j (P.K * (p.val + 1)))

/-- The derived error (24.5): `E = ε + (1/12) Σ_j L_j Δ_j`. -/
def DisplayListPreparation.allowance {a : A} {word : Fin 12 → Fin (N a)}
    (P : DisplayListPreparation E a word) : ℝ := P.ε + (∑ j, P.L j * (P.D j).Δ) / 12

/-- What the experiment yields; `R(p)` is the expected number of distinct
correct spoken words of point value `p` in the complete native V record of
the test. -/
structure DisplayListResult (a : A) (word : Fin 12 → Fin (N a))
    (P : DisplayListPreparation E a word) (m : ℕ) : Prop where
  /-- The actual input is the pair displays, then the free prompt, plus the
  causal consequences of the actual earlier answers. -/
  input : ∀ t : ℝ≥0, t < 32 → ∀ ω, E.observed.input t ω =
    pairDisplayInput P.display P.prompt (P.assigned ω) t +
      P.protocol.reaction t (actualAnswerPast E t ω) ω
  /-- (24.4) for every serial position and point value. -/
  conditional : ∀ j p, P.F j (P.K * ((p : Fin 12).val + 1) - (P.D j).Δ) - P.ε ≤
      μ.real (literalRecall E a word j ∩ assignmentFibre P.assigned j p) /
        μ.real (assignmentFibre P.assigned j p) ∧
    μ.real (literalRecall E a word j ∩ assignmentFibre P.assigned j p) /
        μ.real (assignmentFibre P.assigned j p) ≤ P.F j (P.K * (p.val + 1) + (P.D j).Δ) + P.ε
  /-- (24.5): `|R(p) - R̄(p)| ≤ E`. -/
  error : ∀ p, |(∫ ω, literalCategoryScore E a word P.assigned p m ω ∂μ) -
    DisplayListPreparation.comparison E P p| ≤ DisplayListPreparation.allowance E P
  /-- (24.5): a comparison gap above `2E` gives the strict increase in actual
  spoken recall. -/
  strict : ∀ p q, 2 * DisplayListPreparation.allowance E P <
    DisplayListPreparation.comparison E P q - DisplayListPreparation.comparison E P p →
    (∫ ω, literalCategoryScore E a word P.assigned p m ω ∂μ) <
      ∫ ω, literalCategoryScore E a word P.assigned q m ω ∂μ

/-- The printed preparation of every position derives its read contract on
the good event; the conditional CDF, category and distinct-score theorems
give (24.4) and (24.5) for the complete literal record. -/
theorem native_display_list (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (word : Fin 12 → Fin (N a)) (P : DisplayListPreparation E a word) (m : ℕ)
    (hm : ⌊(32 : ℝ) / (E.observed.member a).pause false⌋₊ + 1 ≤ m) :
    DisplayListResult E a word P m := by
  have hb : ∀ᵐ ω ∂μ, ω ∈ P.G → ∀ j, OpenListPhaseBudget E a (word j) (P.D j)
      (P.remaining j ω) P.K ((P.assigned ω j).val + 1) (P.start j ω) (P.finish j ω) ω := by
    filter_upwards [native_printed_phase E floor a P.output_activity P.response_identity, P.printed]
      with ω hp hc hG j
    have h1 : (1 : ℝ) ≤ (P.assigned ω j).val + 1 := by
      have := Nat.cast_nonneg (α := ℝ) (P.assigned ω j).val
      linarith
    exact hp (word j) (P.D j) (P.remaining j ω) P.K _ (P.start j ω) (P.finish j ω) h1
      (P.activity_rate j) (P.action_bar j) (P.enabled j) (Classical.choice (hc hG j))
  have hs := native_open_assigned_sandwich E floor a word P.D P.remaining P.K P.start P.finish
    P.assigned P.measurable_assignment P.independent P.F P.cdf P.G P.measurable_good P.ε
    (by intro j p; rw [P.balanced]; norm_num) P.good hb
  have he := native_twelve_category_error E a word P.assigned P.D P.K P.ε P.L P.F P.balanced hs
    P.density
  refine ⟨?_, hs, ?_, ?_⟩
  · intro t ht ω
    rw [E.receipts.actual t ω, P.protocol.receipts t ht]
    rfl
  · intro p
    rw [expected_literalCategoryScore E a word P.word_distinct P.assigned P.measurable_assignment p m hm]
    exact he.1 p
  · intro p q hgap
    rw [expected_literalCategoryScore E a word P.word_distinct P.assigned P.measurable_assignment p m hm,
      expected_literalCategoryScore E a word P.word_distinct P.assigned P.measurable_assignment q m hm]
    exact he.2 p q hgap

end
end MindFormal.A937ListDisplay
