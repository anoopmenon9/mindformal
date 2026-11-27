import MindFormal.Example.A897RecallCompletion.TwelveDisplay

set_option linter.style.header false
set_option linter.style.longLine false

/-! The examiner supplies the literal displays and unchanged free prompt.
The same native causal receipt program also carries sensory/task effects
of the actual earlier answers. Neither component resets the experiment. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The two displayed components have disjoint sensory supports. The
lexical drive has no assigned-value argument. Learned propagation from a
numeral into words remains in II/III and the complete input, not here. -/
structure DisplaySupport (wordDrive numeralDrive : Fin 12 → GroupInput A N) where
  lexical : Set ((a : A) × Fin (N a))
  numeral : Set ((a : A) × Fin (N a))
  separated : Disjoint lexical numeral
  word_supported : ∀ j a i, (⟨a, i⟩ : (a : A) × Fin (N a)) ∉ lexical → wordDrive j a i = 0
  numeral_supported : ∀ p a i, (⟨a, i⟩ : (a : A) × Fin (N a)) ∉ numeral → numeralDrive p a i = 0

omit [Fintype A] in
theorem DisplaySupport.numeral_zero_on_lexical
    {wordDrive numeralDrive : Fin 12 → GroupInput A N}
    (C : DisplaySupport wordDrive numeralDrive) (p : Fin 12) (a : A) (i : Fin (N a))
    (hi : (⟨a, i⟩ : (a : A) × Fin (N a)) ∈ C.lexical) : numeralDrive p a i = 0 := by
  apply C.numeral_supported
  intro hn
  exact Set.disjoint_left.mp C.separated hi hn

omit [Fintype A] in
theorem twelveDisplayInput_pair (wordDrive numeralDrive : Fin 12 → GroupInput A N)
    (prompt : GroupInput A N) (assigned : Equiv.Perm (Fin 12)) (j : Fin 12)
    (t : ℝ≥0) (ht : t ∈ Ico (displayStart j) (displayEnd j)) :
    twelveDisplayInput wordDrive numeralDrive prompt assigned t =
      wordDrive j + numeralDrive (assigned j) := by
  classical
  have ht12 : t < 12 := ht.2.trans_le (display_before_recall j)
  simp only [twelveDisplayInput, ht12, ↓reduceIte]
  rw [Finset.sum_eq_single j]
  · exact ite_eq_left ht
  · intro k _ hkj
    have hn : t ∉ Ico (displayStart k) (displayEnd k) := by
      intro hk
      have hs : (j.val : ℝ≥0) ≤ t := ht.1
      have he : t < (j.val : ℝ≥0) + 1 := ht.2
      have hks : (k.val : ℝ≥0) ≤ t := hk.1
      have hke : t < (k.val : ℝ≥0) + 1 := hk.2
      have hjk : j.val = k.val := by
        have h₁ : (j.val : ℝ≥0) < k.val + 1 := hs.trans_lt hke
        have h₂ : (k.val : ℝ≥0) < j.val + 1 := hks.trans_lt he
        have h₁' : j.val < k.val + 1 := by exact_mod_cast h₁
        have h₂' : k.val < j.val + 1 := by exact_mod_cast h₂
        omega
      exact hkj (Fin.ext hjk.symm)
    exact ite_eq_right hn
  · simp

omit [Fintype A] in
theorem lexical_display_fixed {wordDrive numeralDrive : Fin 12 → GroupInput A N}
    (C : DisplaySupport wordDrive numeralDrive) (prompt : GroupInput A N)
    (assigned : Equiv.Perm (Fin 12)) (j : Fin 12) (t : ℝ≥0)
    (ht : t ∈ Ico (displayStart j) (displayEnd j)) (a : A) (i : Fin (N a))
    (hi : (⟨a, i⟩ : (a : A) × Fin (N a)) ∈ C.lexical) :
    twelveDisplayInput wordDrive numeralDrive prompt assigned t a i = wordDrive j a i := by
  rw [twelveDisplayInput_pair wordDrive numeralDrive prompt assigned j t ht]
  change wordDrive j a i + numeralDrive (assigned j) a i = _
  rw [C.numeral_zero_on_lexical _ _ _ hi, add_zero]

/-- Reaction receives the actual strict action past through E.receipts;
it is allowed to change full inputs after answers while the examiner's
free prompt is unchanged. Its physical bounds are paid by preparation. -/
structure CausalDisplayProtocol (wordDrive numeralDrive : Fin 12 → GroupInput A N)
    (prompt : GroupInput A N) (assigned : Ω → Equiv.Perm (Fin 12)) where
  reaction : ℝ≥0 → ((a : A) → FiniteActionHistory (Fin (N a))) → Ω → GroupInput A N
  sensory : DisplaySupport wordDrive numeralDrive
  no_answer : ∀ t history ω,
    (∀ a k, (history a).val k = emptyActionSlot (Fin (N a))) → reaction t history ω = 0
  causal : ∀ (t : ℝ≥0) history other ω,
    (∀ a, actionPast t (history a) = actionPast t (other a)) →
      reaction t history ω = reaction t other ω
  receipts : ∀ t : ℝ≥0, t < 32 → ∀ history ω,
    E.receipts.emit t history ω =
      twelveDisplayInput wordDrive numeralDrive prompt (assigned ω) t + reaction t history ω

def actualAnswerPast (t : ℝ≥0) (ω : Ω) (a : A) : FiniteActionHistory (Fin (N a)) :=
  actionPast t (E.observed.records ⌈t⌉₊ ω a false).val

theorem native_no_answer_input (wordDrive numeralDrive : Fin 12 → GroupInput A N)
    (prompt : GroupInput A N) (assigned : Ω → Equiv.Perm (Fin 12))
    (C : CausalDisplayProtocol E wordDrive numeralDrive prompt assigned)
    (t : ℝ≥0) (ht : t < 32) (ω : Ω)
    (hempty : ∀ a k, (actualAnswerPast E t ω a).val k = emptyActionSlot (Fin (N a))) :
    E.observed.input t ω = twelveDisplayInput wordDrive numeralDrive prompt (assigned ω) t := by
  rw [E.receipts.actual t ω, C.receipts t ht]
  change _ + C.reaction t (actualAnswerPast E t ω) ω = _
  rw [C.no_answer t (actualAnswerPast E t ω) ω hempty, add_zero]

theorem native_causal_display (wordDrive numeralDrive : Fin 12 → GroupInput A N)
    (prompt : GroupInput A N) (assigned : Ω → Equiv.Perm (Fin 12))
    (C : CausalDisplayProtocol E wordDrive numeralDrive prompt assigned) :
    (∀ j t, t ∈ Ico (displayStart j) (displayEnd j) → ∀ ω,
      E.observed.input t ω = wordDrive j + numeralDrive (assigned ω j) +
        C.reaction t (actualAnswerPast E t ω) ω) ∧
    (∀ t, t ∈ Ico (12 : ℝ≥0) 32 → ∀ ω,
      E.observed.input t ω = prompt + C.reaction t (actualAnswerPast E t ω) ω) := by
  have hinput (t : ℝ≥0) (ht : t < 32) (ω : Ω) :
      E.observed.input t ω = twelveDisplayInput wordDrive numeralDrive prompt (assigned ω) t +
        C.reaction t (actualAnswerPast E t ω) ω := by
    rw [E.receipts.actual t ω, C.receipts t ht]
    rfl
  constructor
  · intro j t ht ω
    rw [hinput t ((ht.2.trans_le (display_before_recall j)).trans (by norm_num)),
      twelveDisplayInput_pair wordDrive numeralDrive prompt (assigned ω) j t ht]
  · intro t ht ω
    rw [hinput t ht.2, twelveDisplayInput_prompt wordDrive numeralDrive prompt (assigned ω) t ht]

end
end MindFormal.A897RecallCompletion
