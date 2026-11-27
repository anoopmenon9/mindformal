import MindFormal.Tools.LocalNoise
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Switching the existing common-filtration integral on after a stopping time,
only on an event known at that time. The switch is obtained from the existing
predictable stopped cut. No new integral or filtration is introduced.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- Use `τ` on `A` and never start off `A`. -/
def eventStart (τ : Ω → WithTop ℝ≥0) (A : Set Ω) (ω : Ω) : WithTop ℝ≥0 := by
  classical
  exact if ω ∈ A then τ ω else ⊤

/-- A stopping time restricted to one of its own information events is still
a stopping time. The event is allowed to be unknown before `τ`. -/
theorem isStoppingTime_eventStart {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    IsStoppingTime ℱ (eventStart τ A) := by
  classical
  intro t
  have he : {ω | eventStart τ A ω ≤ t} = A ∩ {ω | τ ω ≤ t} := by
    ext ω
    by_cases hω : ω ∈ A
    · simp [eventStart, hω]
    · simp only [eventStart, hω, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_inter_iff,
        false_and, iff_false]
      exact not_le_of_gt (WithTop.coe_lt_top t)
  rw [he]
  exact hA.2 t

/-- The complement of the stopped cut is the predictable set `A ∩ {τ < t}`. -/
theorem measurableSet_afterEvent {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.2 ∈ A ∧ τ z.2 < z.1} := by
  have he : {z : ℝ≥0 × Ω | z.2 ∈ A ∧ τ z.2 < z.1} = (stopSet (eventStart τ A))ᶜ := by
    ext ⟨t, ω⟩
    by_cases hω : ω ∈ A
    · simp only [eventStart, hω, ↓reduceIte, stopSet, Set.mem_ofPred_eq,
        Set.mem_compl_iff, true_and]
      exact lt_iff_not_ge
    · simp only [eventStart, hω, ↓reduceIte, stopSet, Set.mem_ofPred_eq,
        Set.mem_compl_iff, false_and, false_iff, not_not]
      exact le_top
  rw [he]
  exact (measurableSet_stopSet (isStoppingTime_eventStart hτ hA)).compl

/-- The integral switched on after `τ` only on `A` is, simultaneously at every
time, the indicator of `A` times the increment after `t ∧ τ`. Both the
predictable cut and the integral identity are derived from the existing ones. -/
theorem itoVecCont_afterEvent [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∀ᵐ ω ∂μ, ∀ t,
      itoVecCont B T (fun j ↦ f j - restrictPred (stopSet (eventStart τ A))
        (measurableSet_stopSet (isStoppingTime_eventStart hτ hA)) (f j)) t ω =
      A.indicator (fun ω ↦ itoVecCont B T f t ω -
        stoppedProcess (itoVecCont B T f) τ t ω) ω := by
  classical
  let g := fun j ↦ restrictPred (stopSet (eventStart τ A))
    (measurableSet_stopSet (isStoppingTime_eventStart hτ hA)) (f j)
  have he : (fun j ↦ (f j - g j) + g j) = f := by funext j; abel
  have hadd := itoVecCont_add hB T (fun j ↦ f j - g j) g
  rw [he] at hadd
  filter_upwards [hadd, itoVecCont_stopSet hB T f (isStoppingTime_eventStart hτ hA)]
    with ω ha hs t
  have hz := ha t
  rw [hs t] at hz
  change itoVecCont B T (fun j ↦ f j - g j) t ω = _
  by_cases hω : ω ∈ A
  · simp [stoppedProcess, eventStart, hω] at hz ⊢
    linarith
  · have hst : stoppedProcess (itoVecCont B T f) (eventStart τ A) t ω =
        itoVecCont B T f t ω := stoppedProcess_eq_of_le (by
          simp only [eventStart, hω, ↓reduceIte]
          exact le_top)
    rw [hst] at hz
    rw [Set.indicator_of_notMem hω]
    linarith

end ItoFiltration
end
end MindFormal
