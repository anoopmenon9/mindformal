import MindFormal.Run.A641Awareness.RecurrenceIntervals
set_option linter.style.header false

/-! Joint native awareness gaps on the original finite Brownian ground.
The installed proof uses random-start tightness, a right inverse of the
positive-definite activity Gram matrix and repeated independent future
tubes. It retains the native target, both races, writers and causal world. -/
namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal Matrix

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Every supplied complete native run, at a constant full-rank original
activity loading and normal zero floor, has simultaneous strict low-activity
open intervals arbitrarily late. No initial moments, stationary law,
activity independence, restart property or successful trial is supplied. -/
theorem native_joint_gaps
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (floor : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (uncapped : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none)
    (L : Matrix (Fin (N a)) J ℝ) (hL : (L * L.transpose).PosDef)
    (hloading : ∀ i t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L i j) (α : ℝ) (hα : 0 < α) :
    ∀ᵐ ω ∂μ, ∀ R : ℝ, ∃ u v : ℝ, R < u ∧ u < v ∧ 0 ≤ u ∧
      ∀ t ∈ Ioo u v, ∀ i, mindActivity (E.observed.path a t.toNNReal ω) i < α :=
  A641Awareness.native_empty_intervals E a floor uncapped L hL hloading α hα

/-- An arbitrary path-dependent rotation cannot maintain awareness forever
after any finite time. Even nonmeasurable selection rules are covered: the
event is a subset of the same native null event, with outer probability zero. -/
theorem native_rotation_cannot_avoid
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (floor : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (uncapped : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none)
    (L : Matrix (Fin (N a)) J ℝ) (hL : (L * L.transpose).PosDef)
    (hloading : ∀ i t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L i j) (α : ℝ) (hα : 0 < α)
    (select : Ω → ℝ≥0 → Fin (N a)) :
    μ {ω | ∃ s : ℝ≥0, ∀ t : ℝ≥0, s ≤ t →
      α ≤ mindActivity (E.observed.path a t ω) (select ω t)} = 0 := by
  have he : ∀ᵐ ω ∂μ, ¬ ∃ s : ℝ≥0, ∀ t : ℝ≥0, s ≤ t →
      α ≤ mindActivity (E.observed.path a t ω) (select ω t) := by
    filter_upwards [native_joint_gaps E a floor uncapped L hL hloading α hα] with ω hω
    rintro ⟨s, hs⟩
    obtain ⟨u, v, hsu, huv, hu, hlow⟩ := hω s
    let t : ℝ≥0 := ⟨(u + v) / 2, by linarith⟩
    have hst : s ≤ t := by change (s : ℝ) ≤ (u + v) / 2; linarith
    have ht : (t : ℝ) ∈ Ioo u v := by
      change u < (u + v) / 2 ∧ (u + v) / 2 < v
      constructor <;> linarith
    have hval : mindActivity (E.observed.path a t ω) (select ω t) < α := by
      simpa only [Real.toNNReal_coe] using hlow (t : ℝ) ht (select ω t)
    exact (not_lt_of_ge (hs t hst)) hval
  simpa only [not_not] using ae_iff.mp he

end
end MindFormal.CompanionNativeSupport
