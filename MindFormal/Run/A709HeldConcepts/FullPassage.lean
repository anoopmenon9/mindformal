import MindFormal.Run.A709HeldConcepts.ScalarPassage
import MindFormal.Run.A699Shared.NativeSplit
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal ENNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Separately certified full-learning TARGET envelopes with their paid
failure event. Bounds on the desired response are not fields. -/
structure PassageEnvelope
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (H : ℝ≥0) (α : ℝ) where
  floor : (E.normal.range a).lower (.inr (.inl i)) = some 0
  upper_wall : (E.normal.range a).upper (.inr (.inl i)) = none
  start : ℝ
  initial : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = start
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  lower_integrable : IntervalIntegrable lo volume 0 H
  upper_integrable : IntervalIntegrable hi volume 0 H
  good : Set Ω
  enclosure : NativeRaceEnclosure E a (fun _ : Fin 1 ↦ i) H α
    (fun _ ↦ lo) (fun _ ↦ hi) good
  failure : ℝ
  failure_bound : μ.real goodᶜ ≤ failure

namespace PassageEnvelope
variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {i : Fin (N a)} {H : ℝ≥0} {α : ℝ}
  (Q : PassageEnvelope E a i H α)

def lowerChance : ℝ := max 0 (μ.real {ω |
  movingFirstHit H.coe_nonneg (nativeRate E a) Q.lo Q.lower_integrable Q.start α
    (nativeDriver E a (.inr (.inl i)) H ω) ≤ H} - Q.failure)
def upperChance : ℝ := min 1 (μ.real {ω |
  movingFirstHit H.coe_nonneg (nativeRate E a) Q.hi Q.upper_integrable Q.start α
    (nativeDriver E a (.inr (.inl i)) H ω) ≤ H} + Q.failure)

theorem bounds : Q.lowerChance ≤ nativePassage E a i H α ∧
    nativePassage E a i H α ≤ Q.upperChance := by
  have h := native_adapted_comparison_split E a (fun _ : Fin 1 ↦ i)
    (fun _ ↦ Q.floor) (fun _ ↦ Q.upper_wall) H α (fun _ ↦ Q.start)
    (Q.initial.mono fun _ h _ ↦ h) (fun _ ↦ Q.lo) (fun _ ↦ Q.hi)
    (fun _ ↦ Q.lower_integrable) (fun _ ↦ Q.upper_integrable)
    Q.good Q.enclosure Q.failure Q.failure_bound 0 (fun j ↦ Fin.elim0 j) H le_rfl
  have he : μ.real (raceEvent (nativeConceptTimes E a (fun _ : Fin 1 ↦ i) H α)
      (nativeConceptTimes E a (fun _ : Fin 1 ↦ i) H α) 0 H (fun j ↦ Fin.elim0 j)) =
      nativePassage E a i H α := by
    unfold nativePassage
    congr 1
    ext ω
    simp only [raceEvent, mem_ofPred_eq, nativeConceptTimes, compactFirstHit_horizon_iff,
      Fin.forall_fin_zero, and_true]
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, he,
    lowerChance, upperChance] using h

end PassageEnvelope

/-- Actual full-learner probability differences and the sufficient
separated lower/upper gap, paying both native enclosure failures. This
branch does not require held targets, matched starts or noise. -/
theorem full_learning_advantage
    (Ec Em : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (H : ℝ≥0) (α : ℝ)
    (Qc : PassageEnvelope Ec a i H α) (Qm : PassageEnvelope Em a i H α) :
    Qc.lowerChance - Qm.upperChance ≤
      nativePassage Ec a i H α - nativePassage Em a i H α ∧
    (Qm.upperChance < Qc.lowerChance →
      nativePassage Em a i H α < nativePassage Ec a i H α) := by
  have hc := Qc.bounds
  have hm := Qm.bounds
  constructor
  · linarith
  · intro h
    linarith

end
end MindFormal.A709HeldConcepts
