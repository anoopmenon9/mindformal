import MindFormal.Run.CountableContinuationRepair.ZeroRows

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The union bound charges precisely the selected original rows. In
particular it does not charge value rows for a closed W,x,r subsystem. -/
theorem selected_battery {K : Type*} [Fintype K] (a : A)
    (idx : K → Coord (N := N) (n := n) (V := V) (Λ := Λ) a)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (b G : K → ℝ) (hb : ∀ k, 0 < b k)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ μ.real enclosure)
    (hrow : ∀ ω ∈ enclosure, ∀ t ∈ Ioc 0 H, (t : WithTop ℝ≥0) ≤ τ ω → ∀ k,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) (idx k) j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (G k ^ 2))
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂μ, Q ω) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ k, rowPrice (b k) (G k ^ 2 * (H : ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good, Q ω ∧ ∀ k (t : ℝ≥0), t ≤ H →
        |CompleteProjection.coordinateInnovation E a (idx k) (stopTime (τ ω) t) ω| < b k := by
  obtain ⟨good, hgm, hge, hg, hmass⟩ := finite_certificate_event μ enclosure hm he
    (fun k ↦ {ω | (∃ t ≤ H, b k ≤ |CompleteProjection.stoppedInnovation E a
      (coordinateWeight (idx k)) τ t ω|) ∧ CompleteProjection.stoppedBracket E a
        (coordinateWeight (idx k)) H τ ω ≤ ENNReal.ofReal (G k ^ 2 * (H : ℝ))})
    (fun k ↦ rowPrice (b k) (G k ^ 2 * (H : ℝ)))
    (fun k ↦ CompleteProjection.stopped_tail E a (coordinateWeight (idx k)) H τ hτ
      (mul_nonneg (sq_nonneg _) H.coe_nonneg) (hb k)) hQ
  refine ⟨good, hgm, hge, hmass, ?_⟩
  intro ω hω
  refine ⟨(hg ω hω).1, ?_⟩
  intro k t ht
  by_contra hn
  apply (hg ω hω).2 k
  refine ⟨⟨t, ht, ?_⟩, ?_⟩
  · simpa only [CompleteProjection.stoppedInnovation, coordinate_innovation] using le_of_not_gt hn
  · exact bracket_before E a H τ ω (idx k) (G k) fun s hs hst ↦ hrow ω (hge hω) s hs hst k

end
end MindFormal.A695LearningValue
