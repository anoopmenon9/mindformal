import MindFormal.Run.A923ListPreparation.PrintedPhase
import MindFormal.Example.A897RecallCompletion.CausalDisplay
import MindFormal.Example.A897RecallCompletion.TwelveRecord

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 05.24's whole experiment: twelve one-second word–number displays and the
twenty-second free prompt on one unreset native run, balanced point
assignment independent of the preparation distributions, and the printed
preparation of every serial position on the common good event. The read
contracts, the conditional recall bounds (24.4), the category error and the
strict ordering of actual spoken recall (24.5) are derived. -/
namespace MindFormal.A923ListPreparation
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
  A897RecallCompletion
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The conditional (24.4) sandwich for every position and point value,
from the half-open read contracts on the common good event. -/
theorem native_open_assigned_sandwich (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (word : Fin 12 → Fin (N a)) (D : Fin 12 → ListPhaseModel)
    (remaining : Fin 12 → Ω → ℝ) (K : ℝ)
    (start : Fin 12 → Ω → ℝ) (finish : Fin 12 → Ω → ℝ≥0)
    (assigned : Ω → Equiv.Perm (Fin 12))
    (hmeas : ∀ j, Measurable (fun ω ↦ assigned ω j))
    (hind : ∀ j, IndepFun (fun ω ↦ (D j).Z (remaining j ω)) (fun ω ↦ assigned ω j) μ)
    (F : Fin 12 → ℝ → ℝ) (cdf : ∀ j x, μ.real {ω | (D j).Z (remaining j ω) ≤ x} = F j x)
    (G : Set Ω) (hG : MeasurableSet G) (ε : ℝ)
    (hpositive : ∀ j p, 0 < μ.real (assignmentFibre assigned j p))
    (good : ∀ j p, 1 - ε ≤ μ.real (G ∩ assignmentFibre assigned j p) /
      μ.real (assignmentFibre assigned j p))
    (budget : ∀ᵐ ω ∂μ, ω ∈ G → ∀ j, OpenListPhaseBudget E a (word j) (D j)
      (remaining j ω) K ((assigned ω j).val + 1) (start j ω) (finish j ω) ω) :
    ∀ j p, F j (K * ((p : Fin 12).val + 1) - (D j).Δ) - ε ≤
        μ.real (literalRecall E a word j ∩ assignmentFibre assigned j p) /
          μ.real (assignmentFibre assigned j p) ∧
      μ.real (literalRecall E a word j ∩ assignmentFibre assigned j p) /
          μ.real (assignmentFibre assigned j p) ≤ F j (K * (p.val + 1) + (D j).Δ) + ε := by
  intro j p
  apply conditional_list_sandwich μ (fun ω ↦ (D j).Z (remaining j ω)) (F j)
    (fun ω ↦ assigned ω j) (hind j) p (measurableSet_singleton p)
    ((hmeas j) (measurableSet_singleton p)) (hpositive j p) K (p.val + 1) (D j).Δ ε
    (cdf j) (literalRecall E a word j) G hG (good j p)
  · filter_upwards [native_open_literal_cutoffs E a word j (floor.activity a (word j))
      (floor.upper a (.inr (.inl (word j)))), budget] with ω hcut hb hω hp hz
    have C := hb hω j
    rw [hp] at C
    exact (hcut (D j) (remaining j ω) K (p.val + 1) (start j ω) (finish j ω) C).1 hz
  · filter_upwards [native_open_literal_cutoffs E a word j (floor.activity a (word j))
      (floor.upper a (.inr (.inl (word j)))), budget] with ω hcut hb hω hp hr
    have C := hb hω j
    rw [hp] at C
    exact (hcut (D j) (remaining j ω) K (p.val + 1) (start j ω) (finish j ω) C).2 hr


/-- 05.24's printed experiment and preparation for the word list `word`.
The world is the examiner's literal displays (word `j` with numeral `p` for
one second each, value-free lexical drive on supports disjoint from the
numerals), then the unchanged free prompt, plus the actual causal
consequences of earlier answers. The readout is `O = x`, III responds with
`k(δ) = δ`, every list word is an action content. Each position has a fixed
preparation stratum `D j` (the source's `S_j, x_j⁰, h_j, e₀, d_T, b_x` with
`x_j⁰ + E_x < ω` and `0 < t_j⁻ < t_j⁺ < 1 - g`), a random comparison input
`B_j` (`remaining`), and one credit scale `K`. The assignment is balanced
and independent of `Z_j`, whose CDF is `F_j` with density bound `L_j`; the
common good event has conditional probability at least `1 - ε` under every
assignment; on it every position carries its printed preparation. -/
structure PrintedListPreparation (a : A) (word : Fin 12 → Fin (N a)) where
  assigned : Ω → Equiv.Perm (Fin 12)
  wordDrive : Fin 12 → GroupInput A N
  numeralDrive : Fin 12 → GroupInput A N
  prompt : GroupInput A N
  protocol : CausalDisplayProtocol E wordDrive numeralDrive prompt assigned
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
def PrintedListPreparation.comparison {a : A} {word : Fin 12 → Fin (N a)}
    (P : PrintedListPreparation E a word) (p : Fin 12) : ℝ :=
  twelveMean (fun j ↦ P.F j (P.K * (p.val + 1)))

/-- The derived error (24.5): `E = ε + (1/12) Σ_j L_j Δ_j`. -/
def PrintedListPreparation.allowance {a : A} {word : Fin 12 → Fin (N a)}
    (P : PrintedListPreparation E a word) : ℝ := P.ε + (∑ j, P.L j * (P.D j).Δ) / 12

/-- What the experiment yields. `R(p)` is the expected number of distinct
correct spoken words carrying point value `p` in the complete native V
record of the test (one word per value in each list, so it is that word's
recall probability); intrusions and repeats score nothing. -/
structure PrintedListResult (a : A) (word : Fin 12 → Fin (N a))
    (P : PrintedListPreparation E a word) (m : ℕ) : Prop where
  /-- The actual input is the literal displays, then the free prompt, plus
  the causal consequences of the actual earlier answers. -/
  input : ∀ t : ℝ≥0, t < 32 → ∀ ω, E.observed.input t ω =
    twelveDisplayInput P.wordDrive P.numeralDrive P.prompt (P.assigned ω) t +
      P.protocol.reaction t (actualAnswerPast E t ω) ω
  /-- (24.4) for every serial position and point value. -/
  conditional : ∀ j p, P.F j (P.K * ((p : Fin 12).val + 1) - (P.D j).Δ) - P.ε ≤
      μ.real (literalRecall E a word j ∩ assignmentFibre P.assigned j p) /
        μ.real (assignmentFibre P.assigned j p) ∧
    μ.real (literalRecall E a word j ∩ assignmentFibre P.assigned j p) /
        μ.real (assignmentFibre P.assigned j p) ≤ P.F j (P.K * (p.val + 1) + (P.D j).Δ) + P.ε
  /-- (24.5): `|R(p) - R̄(p)| ≤ E`. -/
  error : ∀ p, |(∫ ω, literalCategoryScore E a word P.assigned p m ω ∂μ) -
    PrintedListPreparation.comparison E P p| ≤ PrintedListPreparation.allowance E P
  /-- (24.5): a comparison gap above `2E` gives the strict increase in actual
  spoken recall. -/
  strict : ∀ p q, 2 * PrintedListPreparation.allowance E P <
    PrintedListPreparation.comparison E P q - PrintedListPreparation.comparison E P p →
    (∫ ω, literalCategoryScore E a word P.assigned p m ω ∂μ) <
      ∫ ω, literalCategoryScore E a word P.assigned q m ω ∂μ

/-- The printed preparation of every position derives its read contract on
the good event; the checked conditional CDF, category and distinct-score
theorems then give (24.4) and (24.5) for the complete literal record. -/
theorem native_printed_list (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (word : Fin 12 → Fin (N a)) (P : PrintedListPreparation E a word) (m : ℕ)
    (hm : ⌊(32 : ℝ) / (E.observed.member a).pause false⌋₊ + 1 ≤ m) :
    PrintedListResult E a word P m := by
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
end MindFormal.A923ListPreparation
