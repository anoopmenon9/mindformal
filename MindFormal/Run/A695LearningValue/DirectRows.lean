import MindFormal.Run.A695LearningValue.SelectedRows
import MindFormal.Run.A678NativeEncounter.Sharp

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Direct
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

/-- The selected original-row union bound with almost-everywhere row
bounds, as supplied by admission on the physical paths. The good event
is constructed, and any almost-sure native equation can be retained in it. -/
theorem selected_rows_ae {K : Type*} [Fintype K] (a : A)
    (idx : K → Coord (N := N) (n := n) (V := V) (Λ := Λ) a)
    (H : ℝ≥0) (b G : K → ℝ) (hb : ∀ k, 0 < b k)
    (hrow : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∀ k,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) (idx k) j‖ₑ ^ 2)
        ≤ ENNReal.ofReal (G k ^ 2))
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂μ, Q ω) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ k, rowPrice (b k) (G k ^ 2 * (H : ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good, Q ω ∧ ∀ k (t : ℝ≥0), t ≤ H →
        |CompleteProjection.coordinateInnovation E a (idx k) t ω| < b k := by
  obtain ⟨good, hgm, _, hg, hmass⟩ := finite_certificate_event μ univ MeasurableSet.univ
    (by simp : 1 - (0 : ℝ) ≤ μ.real univ)
    (fun k ↦ {ω | (∃ t ≤ H, b k ≤ |CompleteProjection.stoppedInnovation E a
      (coordinateWeight (idx k)) (fun _ ↦ (H : WithTop ℝ≥0)) t ω|) ∧
      CompleteProjection.stoppedBracket E a (coordinateWeight (idx k)) H
        (fun _ ↦ (H : WithTop ℝ≥0)) ω ≤ ENNReal.ofReal (G k ^ 2 * (H : ℝ))})
    (fun k ↦ rowPrice (b k) (G k ^ 2 * (H : ℝ)))
    (fun k ↦ CompleteProjection.stopped_tail E a (coordinateWeight (idx k)) H
      (fun _ ↦ (H : WithTop ℝ≥0)) (isStoppingTime_const ℱ H)
      (mul_nonneg (sq_nonneg _) H.coe_nonneg) (hb k)) (hQ.and hrow)
  refine ⟨good, hgm, by simpa using hmass, ?_⟩
  intro ω hω
  refine ⟨(hg ω hω).1.1, ?_⟩
  intro k t ht
  by_contra hn
  apply (hg ω hω).2 k
  refine ⟨⟨t, ht, ?_⟩, ?_⟩
  · have he : stopTime (H : WithTop ℝ≥0) t = t :=
      stopTime_of_le (WithTop.coe_le_coe.mpr ht)
    simpa only [CompleteProjection.stoppedInnovation, coordinate_innovation, he] using le_of_not_gt hn
  · exact bracket_before E a H (fun _ ↦ (H : WithTop ℝ≥0)) ω (idx k) (G k)
      (fun s hs _ ↦ (hg ω hω).1.2 s hs k)

end
end MindFormal.A695LearningValue.Direct
