import MindFormal.Run.A897RecallCompletion.LiteralCutoffs
import MindFormal.Tools.A897RecallCompletion.DistinctScore
import MindFormal.Example.A897RecallCompletion.LiteralProtocol

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Conditional recall probabilities and the strict category gap for
the whole literal native list record, from the physical phase contracts.
The full acquired-preparation-to-contract adapter is still untagged. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def assignmentFibre (assigned : Ω → Equiv.Perm (Fin 12)) (j p : Fin 12) : Set Ω :=
  {ω | assigned ω j = p}

def literalCategoryProbability (a : A) (word : Fin 12 → Fin (N a))
    (assigned : Ω → Equiv.Perm (Fin 12)) (p : Fin 12) : ℝ :=
  ∑ j, μ.real (literalRecall E a word j ∩ assignmentFibre assigned j p)

/-- A category's score is the number of DISTINCT correct spoken labels
in the actual complete prefix. An intrusion contributes nothing. -/
def literalCategoryScore (a : A) (word : Fin 12 → Fin (N a))
    (assigned : Ω → Equiv.Perm (Fin 12)) (p : Fin 12) (m : ℕ) (ω : Ω) : ℝ := by
  classical
  exact ((((literalWords E a word 32 m ω).filter (fun j ↦ assigned ω j = p)).image word).card : ℝ)

theorem literalCategoryScore_distinct (a : A) (word : Fin 12 → Fin (N a))
    (hw : Function.Injective word) (assigned : Ω → Equiv.Perm (Fin 12)) (p : Fin 12)
    (m : ℕ) (hm : ⌊(32 : ℝ) / (E.observed.member a).pause false⌋₊ + 1 ≤ m) (ω : Ω) :
    literalCategoryScore E a word assigned p m ω =
      distinctScore (fun j ↦ literalRecall E a word j ∩ assignmentFibre assigned j p) ω := by
  classical
  unfold literalCategoryScore
  rw [Finset.card_image_of_injective _ hw]
  have hf : (literalWords E a word 32 m ω).filter (fun j ↦ assigned ω j = p) =
      Finset.univ.filter (fun j ↦ ω ∈ literalRecall E a word j ∩ assignmentFibre assigned j p) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_inter_iff,
      literalWords_complete E a word m hm ω j]
    rfl
  rw [hf]
  unfold distinctScore
  apply congrArg (fun f : Finset (Fin 12) ↦ (f.card : ℝ))
  ext j
  simp

theorem expected_literalCategoryScore (a : A) (word : Fin 12 → Fin (N a))
    (hw : Function.Injective word) (assigned : Ω → Equiv.Perm (Fin 12))
    (hmeas : ∀ j, Measurable (fun ω ↦ assigned ω j)) (p : Fin 12)
    (m : ℕ) (hm : ⌊(32 : ℝ) / (E.observed.member a).pause false⌋₊ + 1 ≤ m) :
    (∫ ω, literalCategoryScore E a word assigned p m ω ∂μ) =
      literalCategoryProbability E a word assigned p := by
  simp only [literalCategoryScore_distinct E a word hw assigned p m hm]
  exact expected_distinctScore μ _ (fun j ↦ (literalRecall_measurable E a word j).inter
    ((hmeas j) (measurableSet_singleton p)))

/-- The complete conditional bound for every serial position and point
category. The two recall implications are DERIVED by native_literal_cutoffs;
they are not caller-supplied hypotheses of this consumer. -/
theorem native_assigned_sandwich (floor : A674GeneralNoise.FloorOnly E)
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
    (budget : ∀ᵐ ω ∂μ, ω ∈ G → ∀ j, ListPhaseBudget E a (word j) (D j)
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
  · filter_upwards [native_literal_cutoffs E a word j (floor.activity a (word j))
      (floor.upper a (.inr (.inl (word j)))), budget] with ω hcut hb hω hp hz
    have C := hb hω j
    rw [hp] at C
    exact (hcut (D j) (remaining j ω) K (p.val + 1) (start j ω) (finish j ω) C).1 hz
  · filter_upwards [native_literal_cutoffs E a word j (floor.activity a (word j))
      (floor.upper a (.inr (.inl (word j)))), budget] with ω hcut hb hω hp hr
    have C := hb hω j
    rw [hp] at C
    exact (hcut (D j) (remaining j ω) K (p.val + 1) (start j ω) (finish j ω) C).2 hr

/-- Balanced assignment converts the conditional bounds to the actual
expected DISTINCT category score. Both final error and strictness use
the previously checked twelve-position arithmetic. -/
theorem native_twelve_category_error (a : A) (word : Fin 12 → Fin (N a))
    (assigned : Ω → Equiv.Perm (Fin 12)) (D : Fin 12 → ListPhaseModel)
    (K ε : ℝ) (L : Fin 12 → ℝ) (F : Fin 12 → ℝ → ℝ)
    (balanced : ∀ j p, μ.real (assignmentFibre assigned j p) = 1 / 12)
    (sandwich : ∀ j p, F j (K * ((p : Fin 12).val + 1) - (D j).Δ) - ε ≤
        μ.real (literalRecall E a word j ∩ assignmentFibre assigned j p) /
          μ.real (assignmentFibre assigned j p) ∧
      μ.real (literalRecall E a word j ∩ assignmentFibre assigned j p) /
          μ.real (assignmentFibre assigned j p) ≤ F j (K * (p.val + 1) + (D j).Δ) + ε)
    (density : ∀ j u v, |F j u - F j v| ≤ L j * |u - v|) :
    (∀ p : Fin 12, |literalCategoryProbability E a word assigned p -
      twelveMean (fun j ↦ F j (K * (p.val + 1)))| ≤ ε + (∑ j, L j * (D j).Δ) / 12) ∧
    (∀ p q : Fin 12,
      2 * (ε + (∑ j, L j * (D j).Δ) / 12) <
        twelveMean (fun j ↦ F j (K * (q.val + 1))) - twelveMean (fun j ↦ F j (K * (p.val + 1))) →
      literalCategoryProbability E a word assigned p < literalCategoryProbability E a word assigned q) := by
  have herr (p : Fin 12) : |literalCategoryProbability E a word assigned p -
      twelveMean (fun j ↦ F j (K * (p.val + 1)))| ≤ ε + (∑ j, L j * (D j).Δ) / 12 := by
    unfold literalCategoryProbability
    rw [balanced_distinct_mean μ _ _ (fun j ↦ balanced j p)]
    apply twelve_probability_error
    intro j
    exact cdf_error_of_sandwich _ _ _ _ _ _ (D j).Δ_nonnegative
      (sandwich j p).1 (sandwich j p).2 (density j)
  exact ⟨herr, fun p q hgap ↦ twelve_strict_category_gap _ _ _ _ _ (herr p) (herr q) hgap⟩

end
end MindFormal.A897RecallCompletion
