import MindFormal.Run.GivenCompleteHistory.Read
set_option linter.style.header false

namespace MindFormal.GivenHistoryDynamics
noncomputable section
open MeasureTheory ProbabilityTheory Set GivenCompleteHistory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Both literal native clocks, including the entering releases. -/
def nativeRecord (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
    (a : A) (H : ℝ≥0) (ω : Ω) : Bool → ℕ → ActionSlot (Fin (N a)) :=
  fun c k ↦ (E.observed.records H ω a c).val.val k

theorem nativeRecord_measurable
    (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
    (a : A) (H : ℝ≥0) : Measurable (nativeRecord E a H) := by
  apply Measurable.of_eval
  intro c
  apply Measurable.of_eval
  intro k
  exact (measurable_pi_apply k).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply c).comp
      ((measurable_pi_apply a).comp ((E.observed.measurable_records H).mono (ℱ.le H) le_rfl)))))

/-- One common sample and joint law for the entire word battery. -/
def verdictProbability (a : A)
    (E : List (Fin (N a)) →
      History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
    (H : List (Fin (N a)) → ℝ≥0) (α : ℝ) (w : List (Fin (N a))) (i : Fin (N a)) : ℝ :=
  μ.real {ω | α ≤ activity (E w).observed a (H w) ω i}

theorem verdict_event_measurable (a : A)
    (E : List (Fin (N a)) →
      History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
    (H : List (Fin (N a)) → ℝ≥0) (α : ℝ) (w : List (Fin (N a))) (i : Fin (N a)) :
    MeasurableSet {ω | α ≤ activity (E w).observed a (H w) ω i} :=
  measurableSet_le measurable_const
    (((activity_adapted (E w).observed a i (H w)).mono (ℱ.le (H w))).measurable)

end
end MindFormal.GivenHistoryDynamics
