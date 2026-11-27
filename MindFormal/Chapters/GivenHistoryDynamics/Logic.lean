import MindFormal.Run.GivenHistoryDynamics.Trace
import MindFormal.Run.GivenHistoryDynamics.Records
import MindFormal.Chapters.Ch10.Rules
import MindTag
set_option linter.style.header false

namespace MindFormal.GivenHistoryDynamics
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GivenCompleteHistory GroupsWorld Logic
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

/-- 06.17.2. P: E is the same complete admitted experiment and original
Brownian ground, with arbitrary J, entering traces and all native clocks.
H: admission supplies zero D4 original loadings and zero trace normal push;
no global moment, finite source bank, reset or held input is added.
C: every actual D4 trace equals its entering exponential plus the
convolution of its actual activity at every finite time, on one common
probability-one set. Noise/reflection in I-III and all causal acts remain.
The zero original row and its continuous integral are derived before D4. -/
@[clause "06.17" 2]
theorem result_06_17_2_L575 :
    ∀ᵐ ω ∂μ, ∀ a (j : Fin (N a)) (l : Λ a) (t : ℝ≥0),
    mindTrace (E.observed.path a t ω) j l =
      Real.exp (-(E.observed.member a).rate l * t) *
        mindTrace (E.observed.path a 0 ω) j l +
      (E.observed.member a).rate l * ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-(E.observed.member a).rate l * ((t : ℝ)-s)) *
          mindActivity (state E.observed a ω s) j :=
  trace_convolution E

section Battery
variable (a : A)
  (F : List (Fin (N a)) →
    History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
  (H : List (Fin (N a)) → ℝ≥0) (α : ℝ) (m : ℕ)

/-- 06.18.1, Weakening. P: a, F, H, α, m describe the declared finite
physical word battery on ONE original sample space, Brownian family and
joint law; each F w is its supplied complete native experiment. J is
unrestricted.
H: only the finite word-length qualifications displayed below.
C: all verdict events are measurable and the full rule holds iff its
displayed forbidden majority pattern is absent; one added premise cannot lose a majority verdict.
Probability 1/2 fails strict D7 majority. Actual full activity, learning,
signed normal pushes, focus/actions and causal receipts are read through
F, with no independence, reset trials or acquired-rule conclusion. -/
@[clause "06.18" 1]
theorem result_06_18_1_L575 :
    let p := verdictProbability a F H α
    (∀ w i, MeasurableSet {ω | α ≤ activity (F w).observed a (H w) ω i}) ∧
    (Weakening m (Majority p) ↔
      ¬ ∃ w j i, w.length+1 ≤ m ∧ 1/2 < p w i ∧ p (w++[j]) i ≤ 1/2) := by
  exact ⟨verdict_event_measurable a F H α,
    (majority_tests (verdictProbability a F H α) m
      (fun _ _ ↦ False) (fun _ _ ↦ False)).1⟩

/-- 06.18.2, adjacent Contraction. P: a, F, H, α, m describe the declared finite
physical word battery on ONE original sample space, Brownian family and
joint law; each F w is its supplied complete native experiment. J is
unrestricted.
H: only the finite word-length qualifications displayed below.
C: all verdict events are measurable and the full rule holds iff its
displayed forbidden majority pattern is absent; one versus two adjacent
copies have the same majority verdict.
Probability 1/2 fails strict D7 majority. Actual full activity, learning,
signed normal pushes, focus/actions and causal receipts are read through
F, with no independence, reset trials or acquired-rule conclusion. -/
@[clause "06.18" 2]
theorem result_06_18_2_L575 :
    let p := verdictProbability a F H α
    (∀ w i, MeasurableSet {ω | α ≤ activity (F w).observed a (H w) ω i}) ∧
    (Contraction m (Majority p) ↔
      ¬ ∃ w j i, w.length+2 ≤ m ∧
        ¬ (1/2 < p (w++[j]) i ↔ 1/2 < p (w++[j,j]) i)) := by
  exact ⟨verdict_event_measurable a F H α,
    (majority_tests (verdictProbability a F H α) m
      (fun _ _ ↦ False) (fun _ _ ↦ False)).2.1⟩

/-- 06.18.3, Exchange. P: a, F, H, α, m describe the declared finite
physical word battery on ONE original sample space, Brownian family and
joint law; each F w is its supplied complete native experiment. J is
unrestricted.
H: only the finite word-length qualifications displayed below.
C: all verdict events are measurable and the full rule holds iff its
displayed forbidden majority pattern is absent; permuted physical words
have the same majority verdict.
Probability 1/2 fails strict D7 majority. Actual full activity, learning,
signed normal pushes, focus/actions and causal receipts are read through
F, with no independence, reset trials or acquired-rule conclusion. -/
@[clause "06.18" 3]
theorem result_06_18_3_L575 :
    let p := verdictProbability a F H α
    (∀ w i, MeasurableSet {ω | α ≤ activity (F w).observed a (H w) ω i}) ∧
    (Exchange m (Majority p) ↔
      ¬ ∃ w v i, w.length ≤ m ∧ w.Perm v ∧
        ¬ (1/2 < p w i ↔ 1/2 < p v i)) := by
  exact ⟨verdict_event_measurable a F H α,
    (majority_tests (verdictProbability a F H α) m
      (fun _ _ ↦ False) (fun _ _ ↦ False)).2.2.1⟩

/-- 06.18.4, matched-prefix Cut. P: a, F, H, α, m describe the declared finite
physical word battery on ONE original sample space, Brownian family and
joint law; each F w is its supplied complete native experiment. J is
unrestricted.
H: only the finite word-length qualifications displayed below.
C: all verdict events are measurable and the full rule holds iff its
displayed forbidden majority pattern is absent; the auxiliary premise and
conclusion are tested at the same prefix.
Probability 1/2 fails strict D7 majority. Actual full activity, learning,
signed normal pushes, focus/actions and causal receipts are read through
F, with no independence, reset trials or acquired-rule conclusion. -/
@[clause "06.18" 4]
theorem result_06_18_4_L575 :
    let p := verdictProbability a F H α
    (∀ w i, MeasurableSet {ω | α ≤ activity (F w).observed a (H w) ω i}) ∧
    (Cut m (Majority p) ↔
      ¬ ∃ w j i, w.length+1 ≤ m ∧ 1/2 < p w j ∧
        1/2 < p (w++[j]) i ∧ p w i ≤ 1/2) := by
  exact ⟨verdict_event_measurable a F H α,
    (majority_tests (verdictProbability a F H α) m
      (fun _ _ ↦ False) (fun _ _ ↦ False)).2.2.2.1⟩

/-- 06.18.5, Cautious monotonicity. P: a, F, H, α, m describe the declared finite
physical word battery on ONE original sample space, Brownian family and
joint law; each F w is its supplied complete native experiment. J is
unrestricted.
H: only the finite word-length qualifications displayed below.
C: all verdict events are measurable and the full rule holds iff its
displayed forbidden majority pattern is absent; adding a majority
conclusion cannot remove another majority conclusion.
Probability 1/2 fails strict D7 majority. Actual full activity, learning,
signed normal pushes, focus/actions and causal receipts are read through
F, with no independence, reset trials or acquired-rule conclusion. -/
@[clause "06.18" 5]
theorem result_06_18_5_L575 :
    let p := verdictProbability a F H α
    (∀ w i, MeasurableSet {ω | α ≤ activity (F w).observed a (H w) ω i}) ∧
    (Cautious m (Majority p) ↔
      ¬ ∃ w j i, w.length+1 ≤ m ∧ 1/2 < p w j ∧
        1/2 < p w i ∧ p (w++[j]) i ≤ 1/2) := by
  exact ⟨verdict_event_measurable a F H α,
    (majority_tests (verdictProbability a F H α) m
      (fun _ _ ↦ False) (fun _ _ ↦ False)).2.2.2.2.1⟩

/-- 06.18.6, Reflexivity. P: a, F, H, α, m describe the declared finite
physical word battery on ONE original sample space, Brownian family and
joint law; each F w is its supplied complete native experiment. J is
unrestricted.
H: only the finite word-length qualifications displayed below.
C: all verdict events are measurable and the full rule holds iff its
displayed forbidden majority pattern is absent; each mentioned premise has a majority verdict.
Probability 1/2 fails strict D7 majority. Actual full activity, learning,
signed normal pushes, focus/actions and causal receipts are read through
F, with no independence, reset trials or acquired-rule conclusion. -/
@[clause "06.18" 6]
theorem result_06_18_6_L575 :
    let p := verdictProbability a F H α
    (∀ w i, MeasurableSet {ω | α ≤ activity (F w).observed a (H w) ω i}) ∧
    (Reflexive m (Majority p) ↔
      ¬ ∃ w j, w.length ≤ m ∧ j ∈ w ∧ p w j ≤ 1/2) := by
  exact ⟨verdict_event_measurable a F H α,
    (majority_tests (verdictProbability a F H α) m
      (fun _ _ ↦ False) (fun _ _ ↦ False)).2.2.2.2.2.1⟩

/-- 06.18.7, Semantic closure. P: a, F, H, α, m describe the declared finite
physical word battery on ONE original sample space, Brownian family and
joint law; each F w is its supplied complete native experiment. J is
unrestricted. The extra relation is the source's semantic annotation.
H: only the finite word-length qualifications displayed below.
C: all verdict events are measurable and the full rule holds iff its
displayed forbidden majority pattern is absent; the declared entails annotation is retained.
Probability 1/2 fails strict D7 majority. Actual full activity, learning,
signed normal pushes, focus/actions and causal receipts are read through
F, with no independence, reset trials or acquired-rule conclusion. -/
@[clause "06.18" 7]
theorem result_06_18_7_L575 (entails : Set (Fin (N a)) → Fin (N a) → Prop) :
    let p := verdictProbability a F H α
    (∀ w i, MeasurableSet {ω | α ≤ activity (F w).observed a (H w) ω i}) ∧
    (SemanticClosure m (Majority p) entails ↔
      ¬ ∃ w S i, w.length ≤ m ∧ (∀ j ∈ S, 1/2 < p w j) ∧
        entails S i ∧ p w i ≤ 1/2) := by
  exact ⟨verdict_event_measurable a F H α,
    (majority_tests (verdictProbability a F H α) m
      entails (fun _ _ ↦ False)).2.2.2.2.2.2.1⟩

/-- 06.18.8, Description invariance. P: a, F, H, α, m describe the declared finite
physical word battery on ONE original sample space, Brownian family and
joint law; each F w is its supplied complete native experiment. J is
unrestricted. The extra relation is the source's semantic annotation.
H: only the finite word-length qualifications displayed below.
C: all verdict events are measurable and the full rule holds iff its
displayed forbidden majority pattern is absent; the declared equivalence annotation is retained.
Probability 1/2 fails strict D7 majority. Actual full activity, learning,
signed normal pushes, focus/actions and causal receipts are read through
F, with no independence, reset trials or acquired-rule conclusion. -/
@[clause "06.18" 8]
theorem result_06_18_8_L575 (equiv : (List (Fin (N a)) × Fin (N a)) →
      (List (Fin (N a)) × Fin (N a)) → Prop) :
    let p := verdictProbability a F H α
    (∀ w i, MeasurableSet {ω | α ≤ activity (F w).observed a (H w) ω i}) ∧
    (DescriptionInvariant m (Majority p) equiv ↔
      ¬ ∃ w v i j, w.length ≤ m ∧ v.length ≤ m ∧ equiv (w,i) (v,j) ∧
        ¬ (1/2 < p w i ↔ 1/2 < p v j)) := by
  exact ⟨verdict_event_measurable a F H α,
    (majority_tests (verdictProbability a F H α) m
      (fun _ _ ↦ False) equiv).2.2.2.2.2.2.2⟩

end Battery
end
end MindFormal.GivenHistoryDynamics

