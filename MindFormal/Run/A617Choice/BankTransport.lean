import MindFormal.Run.A617Choice.Variation
import MindFormal.Run.A617Choice.Memory

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def BankTransport : Prop := ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (t : ℝ≥0),
  t ≤ (E.equations.window k).time ω →
  (∀ i j, mindRelation (E.observed.path a t ω) i j =
    mindRelation (E.observed.path a 0 ω) i j +
      (∫ s in (0 : ℝ)..(t : ℝ), GivenCompleteHistory.writer E a ω s.toNNReal (.inl (i, j))) +
      GivenCompleteHistory.innovation E k a (.inl (i, j)) ω t) ∧
  (∀ i b v, mindValue (E.observed.path a t ω) i b v =
    mindValue (E.observed.path a 0 ω) i b v +
      (∫ s in (0 : ℝ)..(t : ℝ),
        GivenCompleteHistory.writer E a ω s.toNNReal (.inr (.inr (.inl (i, b, v))))) +
      GivenCompleteHistory.innovation E k a (.inr (.inr (.inl (i, b, v)))) ω t)

theorem native_bank_transport (boundary : A648CenteredOccupation.NativeBoundaries E) :
    BankTransport E := by
  have hw : ∀ᵐ ω ∂μ, ∀ a i j t,
      E.observed.push a t ω (.inl (i, j)) = 0 :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      A617Market.push_absent E a (.inl (i, j))
        (boundary.relation_lower a i j) (boundary.relation_upper a i j)
  have hv : ∀ᵐ ω ∂μ, ∀ a i b v t,
      E.observed.push a t ω (.inr (.inr (.inl (i, b, v)))) = 0 :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun b ↦
      ae_all_iff.mpr fun v ↦ A617Market.push_absent E a (.inr (.inr (.inl (i, b, v))))
        (boundary.value_lower a i b v) (boundary.value_upper a i b v)
  filter_upwards [GivenCompleteHistory.coordinate_dynamics E, hw, hv]
    with ω he hw hv k a t ht
  constructor
  · intro i j
    simpa only [hw a i j t, add_zero, mindRelation] using
      (he k a t ht (.inl (i, j))).2 t le_rfl
  · intro i b v
    simpa only [hv a i b v t, add_zero, mindValue] using
      (he k a t ht (.inr (.inr (.inl (i, b, v))))).2 t le_rfl

end
end MindFormal.A617Choice
