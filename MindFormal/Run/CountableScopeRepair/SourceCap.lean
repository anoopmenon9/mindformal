import MindFormal.Run.CountableScopeRepair.CompleteProjection
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair.CompleteProjection
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- A permitted upper activity range below the common answer threshold
excludes crossing on the literal supplied complete native history. -/
theorem upper_cap_no_crossing (a : A) (answer : Fin 2 → Fin (N a))
    (cap : Fin 2 → ℝ) (need : ℝ)
    (hc : ∀ i, (E.normal.range a).upper (.inr (.inl (answer i))) = some (cap i))
    (hn : ∀ i, cap i < need) :
    ∀ᵐ ω ∂μ, ∀ i t, mindActivity (E.observed.path a t ω) (answer i) < need := by
  filter_upwards [E.normal.physical_range] with ω hp i t
  exact ((hp a t (.inr (.inl (answer i)))).2 (cap i) (hc i)).trans_lt (hn i)

/-- The source's claimed positive completion mass cannot be obtained from
these admissible capped paths by an activity-qualified answer. -/
theorem upper_cap_crossing_price (a : A) (answer : Fin 2 → Fin (N a))
    (cap : Fin 2 → ℝ) (need : ℝ)
    (hc : ∀ i, (E.normal.range a).upper (.inr (.inl (answer i))) = some (cap i))
    (hn : ∀ i, cap i < need) (H : ℝ≥0) :
    μ {ω | ∃ i t, t ≤ H ∧ need ≤ mindActivity (E.observed.path a t ω) (answer i)} = 0 := by
  apply measure_mono_null (t := {ω | ¬ ∀ i t,
    mindActivity (E.observed.path a t ω) (answer i) < need})
  · rintro ω ⟨i, t, _, h⟩ hlt
    exact (not_lt_of_ge h) (hlt i t)
  · exact ae_iff.mp (upper_cap_no_crossing E a answer cap need hc hn)

end
end MindFormal.CountableScopeRepair.CompleteProjection
