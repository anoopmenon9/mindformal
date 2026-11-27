import MindFormal.Chapters.Ch13.A617Choice.Description
import MindFormal.Chapters.Ch13.A617Choice.Rows
import MindFormal.Chapters.Ch13.A617Choice.Exposure
import MindFormal.Chapters.Ch13.A617Choice.Stationary
import MindFormal.Chapters.Ch13.ProspectRouting
import MindFormal.Chapters.Ch13.ProspectReadTests
import MindFormal.Chapters.Ch13.ProspectComparisons
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- A transparent way to retain an entire already proved proposition,
including all its universal parameters, without omitting a case. -/
def Proven {P : Prop} (_ : P) : Prop := P

/-- 16.17.1, assembled at the full original complete-experiment scope.
The proposition is the conjunction of the complete public
signatures below: PT1.1 vector reference and shared nonlinear teaching,
PT1.2's independently aligned scalar projection, complete-field two-sided
curves and both magnitude/slope loss tests, the actual settled-field
exposure corner, complete finite prospect factorization and its cumulative
variant, certainty factorization and all signed fourfold/framing tests.
Each component retains every hypothesis of its public theorem.

The last components close the earlier full-scope defect: original-row
centered gain-weighted II and all III stationary balances at their true
martingale holds, the native stationary conditional-presence learning
test, and one derived F1 event carrying exact D4, the full forecast
residual and both native local response routes. Qualification, all rivals,
routing error, deadlines and literal carried clocks are paid there.
Representation and learned local calibration remain independent holds;
neither a new optimizer nor arbitrary semantic-circuit acquisition is
assumed or concluded. The algebraic corner is not a noisy mean identity. -/
@[clause "16.17" 1]
theorem result_16_17_1_L621 (T : A595Finite.Template E a H)
    (D : RetainedRead T.comparison) :
    Proven (Prospect.vector_reference (E.observed.member a)) ∧
    Proven (Prospect.shared_value_directions (E.observed.member a)) ∧
    Proven (Prospect.scalar_reduction (E.observed.member a)) ∧
    Proven (Prospect.two_sided_curve (E.observed.member a)) ∧
    Proven (Prospect.complete_loss_tests (E.observed.member a)) ∧
    Proven (Prospect.settled_weights (E.observed.member a)) ∧
    Proven (fun (M K O : ℕ) ↦
      @Prospect.complete_prospect_comparison (N a) (n a) M K O (V a) (Λ a) J
        inferInstance inferInstance (E.observed.member a)) ∧
    Proven (fun (L G : ℕ) ↦
      @Prospect.cumulative_routing (N a) (n a) L G (V a) (Λ a) J
        inferInstance (E.observed.member a)) ∧
    Proven (@Prospect.certainty_factorization) ∧
    Proven (@Prospect.fixed_premium_not_common_weight) ∧
    Proven (@Prospect.framing_read_tests (N a) (n a) (V a) (Λ a) J
      inferInstance (E.observed.member a)) ∧
    Proven (@Prospect.fourfold_read_tests (N a) (n a) (V a) (Λ a) J
      inferInstance (E.observed.member a)) ∧
    Proven (result_16_17_21_L621 E) ∧
    Proven (result_16_17_8_L621 E) ∧
    DescriptionConclusion T D ∧ LocalValueRoute T ∧ RelationOrdering ∧ RelationRoute T :=
  And.intro (Prospect.vector_reference (E.observed.member a))
    (And.intro (Prospect.shared_value_directions (E.observed.member a))
    (And.intro (Prospect.scalar_reduction (E.observed.member a))
    (And.intro (Prospect.two_sided_curve (E.observed.member a))
    (And.intro (Prospect.complete_loss_tests (E.observed.member a))
    (And.intro (Prospect.settled_weights (E.observed.member a))
    (And.intro (fun (M K O : ℕ) ↦
      @Prospect.complete_prospect_comparison (N a) (n a) M K O (V a) (Λ a) J
        inferInstance inferInstance (E.observed.member a))
    (And.intro (fun (L G : ℕ) ↦
      @Prospect.cumulative_routing (N a) (n a) L G (V a) (Λ a) J
        inferInstance (E.observed.member a))
    (And.intro (@Prospect.certainty_factorization)
    (And.intro (@Prospect.fixed_premium_not_common_weight)
    (And.intro (@Prospect.framing_read_tests (N a) (n a) (V a) (Λ a) J
      inferInstance (E.observed.member a))
    (And.intro (@Prospect.fourfold_read_tests (N a) (n a) (V a) (Λ a) J
      inferInstance (E.observed.member a))
    (And.intro (result_16_17_21_L621 E)
    (And.intro (result_16_17_8_L621 E)
    (And.intro (description_conclusion T D)
      (And.intro (local_value_route T)
        (And.intro relation_ordering (relation_route T)))))))))))))))))

end
end MindFormal.A617Choice
