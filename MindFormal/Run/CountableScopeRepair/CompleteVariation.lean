import MindFormal.Run.CountableScopeRepair.CompleteEstimates
import Mathlib.Analysis.BoundedVariation
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair.CompleteProjection
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

theorem bv_const (c : ℝ) (S : Set ℝ≥0) : BoundedVariationOn (fun _ : ℝ≥0 ↦ c) S :=
  (monotone_const.monotoneOn S : MonotoneOn (fun _ : ℝ≥0 ↦ c) S).boundedVariationOn
    (fun _ _ ↦ le_rfl)

theorem bv_sum {C : Type*} (s : Finset C) (f : C → ℝ≥0 → ℝ) (S : Set ℝ≥0)
    (h : ∀ c ∈ s, BoundedVariationOn (f c) S) :
    BoundedVariationOn (fun t ↦ ∑ c ∈ s, f c t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using bv_const 0 S
  | @insert c s hc ih =>
    simpa only [Finset.sum_insert hc] using boundedVariationOn_add_real
      (h c (Finset.mem_insert_self c s)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem bv_neg {f : ℝ≥0 → ℝ} {S : Set ℝ≥0} (h : BoundedVariationOn f S) :
    BoundedVariationOn (fun t ↦ -f t) S := by
  simpa only [BoundedVariationOn, eVariationOn, edist_neg_neg] using h

theorem bv_monotone {f : ℝ≥0 → ℝ} (h : Monotone f) (hc : Continuous f) (H : ℝ≥0) :
    BoundedVariationOn f (Icc 0 H) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  exact (h.monotoneOn (Icc 0 H)).boundedVariationOn
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hC t ht)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def read (a : A) (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := ∑ c, b c * E.observed.path a t ω c

/-- Complete finite variation, retaining both signed normal pushes. -/
def finitePart (a : A) (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (H t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ c, b c * (timePrimitive H (fun s ↦ writer E a s ω c) t + E.observed.push a t ω c)

omit [Countable J] in
theorem accounting (a : A) (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (H : ℝ≥0) (ω : Ω) {t : ℝ≥0} (ht : t ≤ H) :
    read E a b t ω - read E a b 0 ω = finitePart E a b H t ω + innovation E a b t ω := by
  unfold read finitePart innovation coordinateInnovation
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [timePrimitive, min_eq_left ht]
  ring

omit [Countable J] in
theorem writer_integrable (H : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ a c,
    IntegrableOn (fun t ↦ writer E a t ω c) (Ioc 0 H) timeMeasure := by
  have hi (k : ℕ) (a : A) := ae_integrableOn_section
    (((E.equations.window k).drift_square a).integrable one_le_two)
  filter_upwards [E.equations.coverage,
    ae_all_iff.mpr fun k ↦ (E.equations.window k).drift_native,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hi k)] with ω hc hn hi a c
  obtain ⟨k, hk⟩ := hc H
  let w := E.equations.window k
  have hHk := hk.trans (w.time_le ω)
  let L : MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ := ContinuousLinearMap.proj c
  apply Integrable.congr (L.integrable_comp ((hi k a).mono_set (Ioc_subset_Ioc le_rfl hHk)))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hHk) (hn k),
    ae_restrict_mem measurableSet_Ioc] with t hn ht
  change w.drift a (t, ω) c = writer E a t ω c
  rw [hn a, ite_eq_left (ht.2.trans hk)]
  rfl

omit [Countable J] in
theorem finitePart_variation (a : A)
    (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ finitePart E a b H t ω) (Icc 0 H) := by
  filter_upwards [writer_integrable E H, E.normal.lower_monotone, E.normal.upper_monotone,
    E.normal.net] with ω hi hl hu hn
  apply bv_sum Finset.univ _ (Icc 0 H)
  intro c _
  have hp : BoundedVariationOn (fun t ↦ E.observed.push a t ω c) (Icc 0 H) := by
    have hb := boundedVariationOn_add_real
      (bv_monotone (hl a c) ((continuous_apply c).comp (E.normal.lower_continuous a ω)) H)
      (bv_neg (bv_monotone (hu a c)
        ((continuous_apply c).comp (E.normal.upper_continuous a ω)) H))
    have he : EqOn (fun t ↦ E.observed.push a t ω c)
        (fun t ↦ E.normal.lower a t ω c + -E.normal.upper a t ω c) (Icc 0 H) := by
      intro t _
      exact (congrFun (hn a t) c).trans (sub_eq_add_neg _ _)
    unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    exact hb
  exact (bv_const (b c) (Icc 0 H)).mul
    (boundedVariationOn_add_real (timePrimitive_boundedVariation H _ (hi a c)) hp)

/-- Isometry uniqueness on the given complete history. The finite-variation
condition is on the combined drift integral and signed boundary push. -/
theorem stopped_constancy_iff (a : A)
    (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    (∀ᵐ ω ∂μ, ∀ t ≤ H, read E a b (stopTime (τ ω) t) ω = read E a b 0 ω) ↔
    (∀ᵐ ω ∂μ, ∀ t ≤ H, finitePart E a b H (stopTime (τ ω) t) ω = 0) ∧
    (∀ᵐ ω ∂μ, ∀ᵐ (t : ℝ≥0) ∂timeMeasure.restrict (Ioc 0 H),
      (t : WithTop ℝ≥0) ≤ τ ω → ∀ j, loading E a b (t, ω) j = 0) := by
  let w := fun k ↦ (window E a b H k).stop τ hτ
  have hc : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H := window_covers E a b H
  have hload :
      (∀ᵐ ω ∂μ, ∀ᵐ (t : ℝ≥0) ∂timeMeasure.restrict (Ioc 0 H),
        ∀ j, stoppedLoading E a b τ (t, ω) j = 0) ↔
      (∀ᵐ ω ∂μ, ∀ᵐ (t : ℝ≥0) ∂timeMeasure.restrict (Ioc 0 H),
        (t : WithTop ℝ≥0) ≤ τ ω → ∀ j, loading E a b (t, ω) j = 0) := by
    constructor
    · intro h
      filter_upwards [h] with ω h
      filter_upwards [h] with t h ht j
      have hj := h j
      rw [stoppedLoading, indicator_of_mem (show (t, ω) ∈ stopSet τ from ht)] at hj
      exact hj
    · intro h
      filter_upwards [h] with ω h
      filter_upwards [h] with t h j
      by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
      · rw [stoppedLoading, indicator_of_mem (show (t, ω) ∈ stopSet τ from ht)]
        exact h ht j
      · exact indicator_of_notMem (show (t, ω) ∉ stopSet τ from ht) _
  constructor
  · intro hconst
    have hv : ∀ᵐ ω ∂μ,
        BoundedVariationOn (fun t ↦ stoppedInnovation E a b τ t ω) (Icc 0 H) := by
      filter_upwards [hconst, finitePart_variation E a b H] with ω hconst hv
      have hs := boundedVariationOn_stopped (fun t ω ↦ finitePart E a b H t ω) τ H ω hv
      have he : EqOn (fun t ↦ stoppedInnovation E a b τ t ω)
          (fun t ↦ -stoppedProcess (fun t ω ↦ finitePart E a b H t ω) τ t ω) (Icc 0 H) := by
        intro t ht
        have hh := accounting E a b H ω ((stopTime_le (τ ω) t).trans ht.2)
        rw [hconst t ht.2, sub_self] at hh
        change innovation E a b (stopTime (τ ω) t) ω = -finitePart E a b H (stopTime (τ ω) t) ω
        linarith only [hh]
      unfold BoundedVariationOn
      rw [eVariationOn.congr he]
      exact bv_neg hs
    have hl := OriginalWindows.loading_zero_of_variation w hc hv
    have hz := OriginalWindows.path_zero_of_loading w hc hl
    refine ⟨?_, hload.mp hl⟩
    filter_upwards [hconst, hz] with ω hconst hz t ht
    have hh := accounting E a b H ω ((stopTime_le (τ ω) t).trans ht)
    rw [hconst t ht, sub_self, hz t ht, add_zero] at hh
    exact hh.symm
  · rintro ⟨hf, hl⟩
    have hz := OriginalWindows.path_zero_of_loading w hc (hload.mpr hl)
    filter_upwards [hf, hz] with ω hf hz t ht
    have hh := accounting E a b H ω ((stopTime_le (τ ω) t).trans ht)
    rw [hf t ht, hz t ht, zero_add] at hh
    exact sub_eq_zero.mp hh

end
end MindFormal.CountableScopeRepair.CompleteProjection
