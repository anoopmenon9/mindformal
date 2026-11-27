import MindFormal.Run.GroupsWorld.WindowCode
import MindFormal.Tools.GroupsWorld.StoppedReads
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! Native clock prefixes at a finite random cut are known at that cut.
The cutoff does not substitute an independent clock or a common slot. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

theorem knownAt_measurable_finite {E : Type*} [MeasurableSpace E]
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : WithTop ℝ≥0))
    {e : E} {f : Ω → E} (hf : KnownAt ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) e f) :
    Measurable[hτ.measurableSpace] f := by
  intro S hS
  have hi (t : ℝ≥0) : MeasurableSet[ℱ t]
      (f ⁻¹' S ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ t}) := by
    convert ((hf t) hS).inter (hτ t) using 1
    ext ω
    change (f ω ∈ S ∧ (τ ω : WithTop ℝ≥0) ≤ t) ↔
      ((if (τ ω : WithTop ℝ≥0) ≤ t then f ω else e) ∈ S ∧
        (τ ω : WithTop ℝ≥0) ≤ t)
    by_cases h : (τ ω : WithTop ℝ≥0) ≤ t <;> simp only [h, ↓reduceIte, and_true, and_false]
  refine ⟨?_, hi⟩
  have he : f ⁻¹' S = ⋃ k : ℕ, f ⁻¹' S ∩
      {ω | (τ ω : WithTop ℝ≥0) ≤ (k : ℝ≥0)} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_ge (τ ω)
      exact ⟨k, h, WithTop.coe_le_coe.mpr hk⟩
    · rintro ⟨_, h, _⟩
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun k ↦ (le_iSup ℱ (k : ℝ≥0)) _ (hi k)

namespace PrimitiveGroup.NativeContinuation
variable {A J : Type*} [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {hB : BrownianFiltration μ ℱ B}

theorem records_knownAt (r : NativeContinuation G hB) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    KnownAt ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) (emptyGroupClocks A N)
      (fun ω ↦ r.records (τ ω) ω) := by
  intro t
  have hm : Measurable[ℱ t] fun ω ↦ min ((τ ω : WithTop ℝ≥0)) t :=
    (hτ.min_const t).measurable_of_le fun _ ↦ min_le_right _ _
  have hr := r.measurable_records t
  have hc : Measurable[ℱ t] fun ω a c ↦
      (⟨censorHistory (min (τ ω : WithTop ℝ≥0) t) (r.records t ω a c).val,
        censorHistory_chronological _ (r.records t ω a c).property⟩ :
          {h : FiniteActionHistory (Fin (N a)) // ChronologicalHistory h}) := by
    have hv a c : Measurable[ℱ t] fun ω ↦ (r.records t ω a c).val := by
      have he : Measurable fun h : GroupClockHistories A N ↦ (h a c).val :=
        measurable_subtype_coe.comp
          ((measurable_pi_apply c).comp (measurable_pi_apply a))
      exact he.comp hr
    have hq a c : Measurable[ℱ t] fun ω ↦
        (⟨censorHistory (min (τ ω : WithTop ℝ≥0) t) (r.records t ω a c).val,
          censorHistory_chronological _ (r.records t ω a c).property⟩ :
            {h : FiniteActionHistory (Fin (N a)) // ChronologicalHistory h}) :=
      (measurable_censorHistory.comp (hm.prodMk (hv a c))).subtype_mk
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦ hq a c
  have he : (fun ω ↦ if (τ ω : WithTop ℝ≥0) ≤ t then r.records (τ ω) ω
      else emptyGroupClocks A N) =
      fun ω ↦ if (τ ω : WithTop ℝ≥0) ≤ t then
        (fun a c ↦ (⟨censorHistory (min (τ ω : WithTop ℝ≥0) t)
          (r.records t ω a c).val,
          censorHistory_chronological _ (r.records t ω a c).property⟩ :
            {h : FiniteActionHistory (Fin (N a)) // ChronologicalHistory h}))
        else emptyGroupClocks A N := by
    funext ω
    split_ifs with h
    · rw [min_eq_left h]
      exact funext fun a ↦ r.records_prefix (WithTop.coe_le_coe.mp h) ω a
    · rfl
  change Measurable[ℱ t] (fun ω ↦ if (τ ω : WithTop ℝ≥0) ≤ t then
    r.records (τ ω) ω else emptyGroupClocks A N)
  rw [he]
  exact hc.ite (hτ t) measurable_const

theorem measurable_stoppedRecords (r : NativeContinuation G hB) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    Measurable[hτ.measurableSpace] (fun ω ↦ r.records (τ ω) ω) :=
  knownAt_measurable_finite hτ (r.records_knownAt hτ)

theorem measurable_stoppedRawSample (r : NativeContinuation G hB)
    {σ τ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ fun ω ↦ (σ ω : WithTop ℝ≥0))
    (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : WithTop ℝ≥0)) (hle : σ ≤ τ) :
    Measurable[hτ.measurableSpace] (fun ω ↦ r.rawInput (σ ω) ω) :=
  (measurable_progressive_sample r.rawInput_progressive hσ).mono
    (hσ.measurableSpace_mono hτ fun ω ↦ WithTop.coe_le_coe.mpr (hle ω)) le_rfl

end PrimitiveGroup.NativeContinuation
end
end MindFormal.GroupsWorld
