import MindFormal.Run.A595Finite.Template
set_option linter.style.header false

/-! Centered entering-bank bounds on F1's original event. This is the
coordinate integration step already used to close F1's box. It adds no
solver, probability construction, physical regulator or success premise. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB} {a : A} {H : ℝ≥0}
  {P : A595Finite.Parameters E a H}

theorem writer_ranges {ω : Ω} (R : SharpRealization E a ω) (hω : ω ∈ P.stream)
    (hb : ∀ t ≤ H, InCorridorBox 0 P.X P.Xr P.W P.v (E.observed.path a t ω))
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ P.allowance c)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    (∀ i j, |mindRelation (E.observed.path a t.toNNReal ω) i j -
      mindRelation (E.observed.path a 0 ω) i j| ≤
        P.FW i j * t + P.allowance (.inl (i,j))) ∧
    (∀ i b τ, |mindValue (E.observed.path a t.toNNReal ω) i b τ -
      mindValue (E.observed.path a 0 ω) i b τ| ≤
        P.Fv i b τ * t + P.allowance (.inr (.inr (.inl (i,b,τ))))) := by
  have hbox (s : ℝ) (hs : s ∈ Ioo 0 t) :
      InCorridorBox 0 P.X P.Xr P.W P.v (R.path.state s) := by
    rw [R.state]
    exact hb s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans ht.2))
  have hinput (s : ℝ) (hs : s ∈ Ioo 0 t) : R.path.input s ∈ P.inputs := by
    rw [R.input]
    exact P.input ω hω _ (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans ht.2))
  constructor
  · intro i j
    have hw := R.path.coord_bound (.inl (i,j)) rfl ht.1 (fun s hs ↦ by
      rw [R.data]
      exact P.relation _ (hbox s hs) _ _ (R.path.input_nonneg s)
        (hinput s hs) (R.path.pulse_mem s) i j)
    rw [R.state,R.state,Real.toNNReal_zero] at hw
    exact hw.trans (add_le_add le_rfl
      (hn (.inl (i,j)) _ (Real.toNNReal_le_iff_le_coe.mpr ht.2)))
  · intro i b τ
    have hv := R.path.coord_bound (.inr (.inr (.inl (i,b,τ)))) rfl ht.1 (fun s hs ↦ by
      rw [R.data]
      exact P.value _ (hbox s hs) _ _ (R.path.input_nonneg s)
        (hinput s hs) (R.path.pulse_mem s) i b τ)
    rw [R.state,R.state,Real.toNNReal_zero] at hv
    exact hv.trans (add_le_add le_rfl
      (hn (.inr (.inr (.inl (i,b,τ)))) _ (Real.toNNReal_le_iff_le_coe.mpr ht.2)))

/-- Retains the original SharpRealization and entering-bank movements while
using the installed F1 event once. The full original J13 comparison remains
certified for every time/content on this same event. -/
theorem centered_event [Finite J] (T : A595Finite.Template E a H) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧
        ∃ R : SharpRealization E a ω,
          (∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ T.parameters.allowance c) ∧
          ∀ t ∈ Icc 0 (H : ℝ),
            (∀ i j, |mindRelation (E.observed.path a t.toNNReal ω) i j -
              mindRelation (E.observed.path a 0 ω) i j| ≤
                T.parameters.FW i j * t + T.parameters.allowance (.inl (i,j))) ∧
            (∀ i b τ, |mindValue (E.observed.path a t.toNNReal ω) i b τ -
              mindValue (E.observed.path a 0 ω) i b τ| ≤
                T.parameters.Fv i b τ * t +
                  T.parameters.allowance (.inr (.inr (.inl (i,b,τ))))) := by
  obtain ⟨good,hm,hs,hp,he⟩ := T.noise.event
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  obtain ⟨R,hx,hb,hn⟩ := he ω hω
  exact ⟨⟨hs hω,hx,hb,fun t ht i ↦
    T.comparison.path_error R (hs hω) hb hn ht i⟩,R,hn,
    fun _ ht ↦ writer_ranges R (hs hω) hb hn ht⟩

end
end MindFormal.A617Judgment
