import MindFormal.Run.GroupsWorld.PrimitiveWorld
set_option linter.style.header false

/-! Progressive causal receipts can be switched at native stopping times
without imposing an integrable deterministic bound on the raw stream. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

def switchInput (τ : Ω → WithTop ℝ≥0) (u v : ℝ≥0 → Ω → E)
    (t : ℝ≥0) (ω : Ω) : E :=
  if τ ω < (t : WithTop ℝ≥0) then v t ω else u t ω

theorem progressive_switchInput {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {u v : ℝ≥0 → Ω → E} (hu : Progressive ℱ u) (hv : Progressive ℱ v) :
    Progressive ℱ (switchInput τ u v) := by
  intro t
  exact (hv t).piecewise (measurableSet_after hτ t) (hu t)

theorem locallyBounded_switchInput {τ : Ω → WithTop ℝ≥0}
    {u v : ℝ≥0 → Ω → E}
    (hu : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hv : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖v t ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖switchInput τ u v t ω‖ ≤ R := by
  filter_upwards [hu, hv] with ω huω hvω T
  obtain ⟨U, hU⟩ := huω T
  obtain ⟨V, hV⟩ := hvω T
  refine ⟨max U V, fun t ht ↦ ?_⟩
  unfold switchInput
  split_ifs
  · exact (hV t ht).trans (le_max_right _ _)
  · exact (hU t ht).trans (le_max_left _ _)

omit mΩ [NormedAddCommGroup E] in
theorem switchInput_of_le (τ : Ω → WithTop ℝ≥0) (u v : ℝ≥0 → Ω → E)
    {t : ℝ≥0} {ω : Ω} (ht : (t : WithTop ℝ≥0) ≤ τ ω) :
    switchInput τ u v t ω = u t ω := ite_eq_right (not_lt.mpr ht)

omit [NormedAddCommGroup E] in
theorem knownAt_map {D F : Type*} [MeasurableSpace D] [MeasurableSpace F]
    {τ : Ω → WithTop ℝ≥0} {e : D} {h : Ω → D}
    (hh : KnownAt ℱ τ e h) {f : D → F} (hf : Measurable f) :
    KnownAt ℱ τ (f e) (fun ω ↦ f (h ω)) := by
  intro t
  convert hf.comp (hh t) using 1
  funext ω
  simp only [Function.comp_apply]
  split_ifs <;> rfl

section World
variable {A : Type*} [Fintype A] {N : A → ℕ}
  {sensed : (a : A) → Finset (Fin (N a))}

omit [NormedAddCommGroup E] in
theorem PrimitiveWorld.read_progressive (W : PrimitiveWorld μ ℱ sensed)
    (h : ActionHistories A N) : Progressive ℱ (fun t ω ↦ W.read t h ω) := by
  intro t
  exact ((W.progressive t).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).stronglyMeasurable

omit [NormedAddCommGroup E] in
theorem PrimitiveWorld.read_locallyBounded (W : PrimitiveWorld μ ℱ sensed)
    (h : ActionHistories A N) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖W.read t h ω‖ ≤ R := by
  filter_upwards [W.common_bound] with ω hω T
  obtain ⟨R, _, hR⟩ := hω h T
  exact ⟨R, hR⟩

end World
end
end MindFormal.GroupsWorld
