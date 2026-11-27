import MindFormal.Run.CountableContinuationRepair.Rows
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableScopeRepair
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Strict crossing has zero probability at zero bracket, including allowance zero. -/
theorem zero_bracket_crossing (a : A)
    (w : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    μ.real {ω | (∃ t ≤ H, 0 < |CompleteProjection.stoppedInnovation E a w τ t ω|) ∧
      CompleteProjection.stoppedBracket E a w H τ ω ≤ 0} = 0 := by
  let bad (k : ℕ) := {ω | (∃ t ≤ H, (1 / (k + 1 : ℝ)) ≤
    |CompleteProjection.stoppedInnovation E a w τ t ω|) ∧
      CompleteProjection.stoppedBracket E a w H τ ω ≤ ENNReal.ofReal 0}
  have hn (k : ℕ) : μ (bad k) = 0 := by
    have h := CompleteProjection.stopped_tail E a w H τ hτ (allowance := 1 / (k+1:ℝ))
      (cap := 0) le_rfl (by positivity)
    have hz : μ.real (bad k) = 0 := le_antisymm (by simpa [bad, rowPrice] using h) measureReal_nonneg
    exact (measureReal_eq_zero_iff (μ := μ)).mp hz
  apply (measureReal_eq_zero_iff (μ := μ)).mpr
  apply measure_mono_null (t := ⋃ k, bad k) _ (measure_iUnion_null hn)
  intro ω hω
  obtain ⟨⟨t, ht, hp⟩, hb⟩ := hω
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hp
  exact mem_iUnion.mpr ⟨k, ⟨⟨t, ht, hk.le⟩, by simpa using hb⟩⟩

/-- RP6's closed noise battery includes exactly zero original rows and zero
allowances; positive rows retain their original exponential price. -/
theorem battery_before_closed (a : A) (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (b G : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ)
    (hb : ∀ c, 0 ≤ b c) (hzero : ∀ c, b c = 0 → G c = 0)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ μ.real enclosure)
    (hrow : ∀ ω ∈ enclosure, ∀ t ∈ Ioc 0 H, (t : WithTop ℝ≥0) ≤ τ ω → ∀ c,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (G c ^ 2))
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂μ, Q ω) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, rowPrice (b c) (G c ^ 2 * (H : ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good, Q ω ∧ ∀ c (t : ℝ≥0), t ≤ H →
        |CompleteProjection.coordinateInnovation E a c (stopTime (τ ω) t) ω| ≤ b c := by
  let bad (c) := {ω | (∃ t ≤ H, b c < |CompleteProjection.stoppedInnovation E a
      (coordinateWeight c) τ t ω|) ∧ CompleteProjection.stoppedBracket E a
        (coordinateWeight c) H τ ω ≤ ENNReal.ofReal (G c ^ 2 * (H : ℝ))}
  have hp (c) : μ.real (bad c) ≤ rowPrice (b c) (G c ^ 2 * (H : ℝ)) := by
    by_cases hz : b c = 0
    · have hg := hzero c hz
      simpa [bad, hz, hg, rowPrice] using (zero_bracket_crossing E a (coordinateWeight c) H τ hτ).le
    · have hc : 0 < b c := lt_of_le_of_ne (hb c) (Ne.symm hz)
      refine (measureReal_mono ?_).trans (CompleteProjection.stopped_tail E a
        (coordinateWeight c) H τ hτ (mul_nonneg (sq_nonneg _) H.coe_nonneg) hc)
      rintro ω ⟨⟨t, ht, hh⟩, hv⟩
      exact ⟨⟨t, ht, hh.le⟩, hv⟩
  obtain ⟨good, hgm, hge, hg, hmass⟩ := finite_certificate_event μ enclosure hm he bad
    (fun c ↦ rowPrice (b c) (G c ^ 2 * (H : ℝ))) hp hQ
  refine ⟨good, hgm, hge, hmass, ?_⟩
  intro ω hω
  refine ⟨(hg ω hω).1, ?_⟩
  intro c t ht
  by_contra hn
  apply (hg ω hω).2 c
  refine ⟨⟨t, ht, ?_⟩, ?_⟩
  · simpa only [CompleteProjection.stoppedInnovation, coordinate_innovation] using lt_of_not_ge hn
  · exact bracket_before E a H τ ω c (G c) fun s hs hst ↦ hrow ω (hge hω) s hs hst c

end
end MindFormal.CountableContinuationRepair
