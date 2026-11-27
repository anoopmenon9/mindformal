import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

/-- A shared zero atom rules out independence when each marginal also has
positive mass away from the incompatible zero/nonzero rectangle. -/
theorem not_indep_of_zero_rectangle {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : μ {ω | f ω ≠ 0} ≠ 0) (hg : μ {ω | g ω = 0} ≠ 0)
    (hfg : μ {ω | f ω ≠ 0 ∧ g ω = 0} = 0) : ¬ IndepFun f g μ := by
  intro hi
  have h := hi.measure_inter_preimage_eq_mul ({0}ᶜ : Set ℝ) {0}
    (measurableSet_singleton 0).compl (measurableSet_singleton 0)
  change μ {ω | f ω ≠ 0 ∧ g ω = 0} =
    μ {ω | f ω ≠ 0} * μ {ω | g ω = 0} at h
  exact mul_ne_zero hf hg (h.symm.trans hfg)

/-- A nonzero right derivative supplies nonzero values at countably many
deterministic times approaching zero. There is no supplied realized event. -/
theorem nonzero_section_of_derivative {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt f d (Ici 0) 0) (hd0 : d ≠ 0) :
    ∃ n : ℕ, f (1 / ((n : ℝ) + 1)) ≠ f 0 := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp
    (hd.mono Ioi_subset_Ici_self)
  have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun _ ↦ by change (0 : ℝ) < 1 / _; positivity⟩
  obtain ⟨n, hn⟩ := ((hs.comp ht).eventually
    (isOpen_compl_singleton.mem_nhds hd0)).exists
  change slope f 0 (1 / ((n : ℝ) + 1)) ≠ 0 at hn
  refine ⟨n, fun he ↦ hn ?_⟩
  rw [slope, he, vsub_self, smul_zero]

theorem exists_nonzero_section {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {C : Set Ω} (hC : μ C ≠ 0) (F : ℕ → Ω → ℝ)
    (hF : ∀ ω ∈ C, ∃ n, F n ω ≠ 0) :
    ∃ n, μ (C ∩ {ω | F n ω ≠ 0}) ≠ 0 := by
  by_contra! h
  have hs : C ⊆ ⋃ n, C ∩ {ω | F n ω ≠ 0} := by
    intro ω hω
    obtain ⟨n, hn⟩ := hF ω hω
    exact mem_iUnion.mpr ⟨n, hω, hn⟩
  exact hC (measure_mono_null hs (measure_iUnion_null h))

/-- Masking a nontrivial drift with an initially known stop gives a genuine
dependence witness, even if the unmasked Brownian endpoint has no atom. -/
theorem masked_not_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {C : Set Ω} {f g : Ω → ℝ}
    (hC : μ Cᶜ ≠ 0) (hf : μ (C ∩ {ω | f ω ≠ 0}) ≠ 0)
    (hg : μ {ω | g ω = 0} = 0) :
    ¬ IndepFun (C.indicator f) (C.indicator g) μ := by
  apply not_indep_of_zero_rectangle
  · have hs : C ∩ {ω | f ω ≠ 0} ⊆ {ω | C.indicator f ω ≠ 0} := by
      intro ω hω
      change C.indicator f ω ≠ 0
      rw [indicator_of_mem hω.1]
      exact hω.2
    exact fun h ↦ hf (measure_mono_null hs h)
  · have hs : Cᶜ ⊆ {ω | C.indicator g ω = 0} := by
      intro ω hω
      exact indicator_of_notMem hω g
    exact fun h ↦ hC (measure_mono_null hs h)
  · apply measure_mono_null (t := {ω | g ω = 0}) _ hg
    intro ω hω
    by_cases hc : ω ∈ C
    · change g ω = 0
      have hh : C.indicator g ω = 0 := hω.2
      rwa [indicator_of_mem hc] at hh
    · exact False.elim (hω.1 (indicator_of_notMem hc f))

end
end MindFormal.CompanionFoundations
