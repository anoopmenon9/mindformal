import MindFormal.Run.CountableContinuationRepair.Outcomes

set_option linter.style.header false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal

/-- Transfer two inclusions on one priced event. The event and its price
are outputs of the coefficient certificate in the consumer below. -/
theorem event_sandwich {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {good lower actual upper : Set Ω} {ε : ℝ}
    (hm : MeasurableSet good) (hp : 1 - ε ≤ μ.real good)
    (hl : lower ∩ good ⊆ actual) (hu : actual ∩ good ⊆ upper) :
    μ.real lower - ε ≤ μ.real actual ∧ μ.real actual ≤ μ.real upper + ε := by
  have hc : μ.real goodᶜ ≤ ε := by
    linarith [probReal_add_probReal_compl (μ := μ) hm]
  have hlow : lower ⊆ actual ∪ goodᶜ := by
    intro ω hω
    by_cases hg : ω ∈ good
    · exact Or.inl (hl ⟨hω, hg⟩)
    · exact Or.inr hg
  have hupp : actual ⊆ upper ∪ goodᶜ := by
    intro ω hω
    by_cases hg : ω ∈ good
    · exact Or.inl (hu ⟨hω, hg⟩)
    · exact Or.inr hg
  constructor
  · have hh : μ.real lower ≤ μ.real actual + μ.real goodᶜ :=
      (measureReal_mono hlow).trans (measureReal_union_le actual goodᶜ)
    linarith
  · have hh : μ.real actual ≤ μ.real upper + μ.real goodᶜ :=
      (measureReal_mono hupp).trans (measureReal_union_le upper goodᶜ)
    linarith

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

def completeRecall (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) (a : A) (H : ℝ≥0) (i : Fin (N a)) (α : ℝ) : Set Ω :=
  {ω | ∃ t ≤ H, α ≤ mindActivity (E.observed.path a t ω) i}

def referenceRecall (C : CorridorControl E a H) (i : Fin (N a)) (α : ℝ) : Set Ω :=
  {ω | ∃ t ≤ H, α ≤ mindActivity (C.reference.path ω t) i}

/-- Derives every finite-run recall bound from the original-noise full
state event, with the same entering uncertainty and mode/input budget. -/
theorem complete_certificate [Countable J] (C : CorridorControl E a H) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.enclosure ∧
      1 - C.failure ≤ μ.real good ∧
      (∀ ω ∈ good, C.Tube ω ∧ ∀ α, C.Protected ω α) ∧
      ∀ i α,
        μ.real (referenceRecall C i (α + C.error)) - C.failure ≤
          μ.real (completeRecall E a H i α) ∧
        μ.real (completeRecall E a H i α) ≤
          μ.real (referenceRecall C i (α - C.error)) + C.failure := by
  obtain ⟨good, hm, he, hp, ht⟩ := C.certificate
  refine ⟨good, hm, he, hp, fun ω hω ↦ ⟨ht ω hω, (ht ω hω).protected⟩, ?_⟩
  intro i α
  apply event_sandwich μ hm hp
  · rintro ω ⟨⟨t, htH, hr⟩, hω⟩
    refine ⟨t, htH, ?_⟩
    have hh := (abs_le.mp ((ht ω hω).coordinate t htH (.inr (.inl i)))).1
    change -C.error ≤ mindActivity (E.observed.path a t ω) i -
      mindActivity (C.reference.path ω t) i at hh
    linarith
  · rintro ω ⟨⟨t, htH, ha⟩, hω⟩
    refine ⟨t, htH, ?_⟩
    have hh := (abs_le.mp ((ht ω hω).coordinate t htH (.inr (.inl i)))).2
    change mindActivity (E.observed.path a t ω) i -
      mindActivity (C.reference.path ω t) i ≤ C.error at hh
    linarith

end
end MindFormal.A595Carried
