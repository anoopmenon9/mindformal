import MindFormal.Run.CountableContinuationRepair.Rows

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair ItoFiltration
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Finite-horizon allowances on every original coordinate. The same
event retains any already derived almost-sure native identities. The
enclosure/preparation exclusion is charged once; no independence or
conditioning on successful noise is used. A local box consumer instead
uses battery_before at its first exit and proves no exit separately. -/
theorem native_noise_budget (a : A) (H : ℝ≥0)
    (b G : CountableContinuationRepair.Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ)
    (hb : ∀ c, 0 < b c) (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ μ.real enclosure)
    (hrow : ∀ ω ∈ enclosure, ∀ t ∈ Ioc 0 H, ∀ c,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (G c ^ 2))
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂μ, Q ω) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, rowPrice (b c) (G c ^ 2 * (H : ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good, Q ω ∧ ∀ c (t : ℝ≥0), t ≤ H →
        |CompleteProjection.coordinateInnovation E a c t ω| < b c := by
  obtain ⟨good, hgm, hge, hmass, hg⟩ :=
    CountableContinuationRepair.battery_before E a H (fun _ ↦ (H : WithTop ℝ≥0))
      (isStoppingTime_const ℱ H) b G hb enclosure hm he
      (fun ω hω t ht _ c ↦ hrow ω hω t ht c) hQ
  refine ⟨good, hgm, hge, hmass, ?_⟩
  intro ω hω
  refine ⟨(hg ω hω).1, ?_⟩
  intro c t ht
  have hh := (hg ω hω).2 c t ht
  rw [stopTime_of_le (show (t : WithTop ℝ≥0) ≤ H from WithTop.coe_le_coe.mpr ht)] at hh
  exact hh

end
end MindFormal.A881NativeBudgets
