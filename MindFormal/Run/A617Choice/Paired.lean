import MindFormal.Run.A617Choice.Finite

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : A595Finite.Parameters E a H}

structure BinaryHeldRead (C : A595Finite.Read P) extends HeldRead C where
  port : Fin 2 → Fin (N a)
  injective : Function.Injective port
  offered_eq : ∀ j, offered j = true ↔ ∃ b, j = port b

namespace BinaryHeldRead
variable {C : A595Finite.Read P} (D : BinaryHeldRead C)

theorem offered_port (b : Fin 2) : D.offered (D.port b) = true :=
  (D.offered_eq _).2 ⟨b, rfl⟩

theorem native_zero {ω : Ω} (hc : C.Certified ω) (slot : ℕ)
    (released : E.observed.nativeRelease H ω a D.clock slot = 0)
    (deadline : D.need (D.port 0) + D.error < held D.ν (D.target (D.port 0)) H)
    (cross : (D.need (D.port 0) + D.error) * D.target (D.port 1) <
      (D.need (D.port 1) - D.error) * D.target (D.port 0)) :
    ∃ t ∈ Icc 0 (H : ℝ),
      (E.observed.records H ω a D.clock).val.val slot = (t, Sum.inl (D.port 0)) := by
  apply D.toHeldRead.inner hc slot (D.port 0) released (D.offered_port 0) deadline
  intro j hj ho _
  obtain ⟨b, rfl⟩ := (D.offered_eq j).1 ho
  fin_cases b
  · exact False.elim (hj rfl)
  · exact cross

end BinaryHeldRead

/-- One event per preparation, with no independence and no reset.
Any finite number of repeated questions inside a preparation share it. -/
theorem held_battery [Finite J] {I K : Type*} [Fintype I]
    {E : I → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    {a : I → A} {H : I → ℝ≥0}
    (T : ∀ i, A595Finite.Template (E i) (a i) (H i)) (preparation : K → I)
    (D : ∀ k, BinaryHeldRead (T (preparation k)).comparison) (slot : K → ℕ)
    (released : ∀ k ω, ω ∈ (T (preparation k)).parameters.stream →
      (E (preparation k)).observed.nativeRelease (H (preparation k)) ω
        (a (preparation k)) (D k).clock (slot k) = 0)
    (deadline : ∀ k, (D k).need ((D k).port 0) + (D k).error <
      held (D k).ν ((D k).target ((D k).port 0)) (H (preparation k)))
    (cross : ∀ k,
      ((D k).need ((D k).port 0) + (D k).error) * (D k).target ((D k).port 1) <
      ((D k).need ((D k).port 1) - (D k).error) * (D k).target ((D k).port 0)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ i, (T i).noise.failure) ≤ μ.real good ∧
      ∀ ω ∈ good, (∀ i, (T i).comparison.Certified ω) ∧
        ∀ k, ∃ t ∈ Icc 0 (H (preparation k) : ℝ),
          ((E (preparation k)).observed.records (H (preparation k)) ω
            (a (preparation k)) (D k).clock).val.val (slot k) =
              (t, Sum.inl ((D k).port 0)) := by
  obtain ⟨good, hm, hp, hc⟩ := A595Finite.Template.finite_event T
  exact ⟨good, hm, hp, fun ω hω ↦ ⟨hc ω hω, fun k ↦
    (D k).native_zero (hc ω hω _) (slot k)
      (released k ω (hc ω hω _).stream) (deadline k) (cross k)⟩⟩

end
end MindFormal.A617Choice
