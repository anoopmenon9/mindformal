import MindFormal.Tools.A914PrimitiveLaw.EnlargeIto
import MindFormal.Run.A897RecallCompletion.ProductExperiment
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 8

/-! Complete native experiments survive two changes of ground that do not
touch the samples: a larger filtration for which the sources stay Brownian,
and sources replaced by indistinguishable ones. Paths, pushes, records,
received inputs and both clocks are unchanged; only the stochastic integrals
are re-read, and they agree on one null set for all times. -/

namespace MindFormal.A914PrimitiveLaw
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open GroupsWorld ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ ℱ' : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

theorem prod_le_prod {X : Type*} [MeasurableSpace X] {m m' : MeasurableSpace Ω} (h : m ≤ m') :
    (inferInstance : MeasurableSpace X).prod m ≤ (inferInstance : MeasurableSpace X).prod m' :=
  sup_le_sup_left (MeasurableSpace.comap_mono h) _

section Enlarge
variable (hle : ∀ t, ℱ t ≤ ℱ' t)

def observed_enlarge (r : ObservedContinuation μ ℱ A N n V Λ J) :
    ObservedContinuation μ ℱ' A N n V Λ J where
  member := r.member
  pause_positive := r.pause_positive
  release := r.release
  release_measurable a := (r.release_measurable a).mono (hle 0) le_rfl
  pulseRemaining := r.pulseRemaining
  pulse_measurable a := (r.pulse_measurable a).mono (hle 0) le_rfl
  path := r.path
  adapted a t := (r.adapted a t).mono (hle t)
  continuous := r.continuous
  physical := r.physical
  push := r.push
  push_adapted a t := (r.push_adapted a t).mono (hle t)
  push_continuous := r.push_continuous
  input := r.input
  input_progressive H := (r.input_progressive H).mono (prod_le_prod (hle H))
  input_locallyBounded := r.input_locallyBounded
  input_nonnegative := r.input_nonnegative
  input_sensed := r.input_sensed

theorem records_enlarge (r : ObservedContinuation μ ℱ A N n V Λ J) (H : ℝ≥0) (ω : Ω) (a : A) :
    (observed_enlarge hle r).records H ω a = r.records H ω a := rfl

def normal_enlarge (r : ObservedContinuation μ ℱ A N n V Λ J) (q : r.NormalPush) :
    (observed_enlarge hle r).NormalPush where
  range := q.range
  lower := q.lower
  upper := q.upper
  lower_adapted a t := (q.lower_adapted a t).mono (hle t)
  upper_adapted a t := (q.upper_adapted a t).mono (hle t)
  lower_continuous := q.lower_continuous
  upper_continuous := q.upper_continuous
  lower_monotone := q.lower_monotone
  upper_monotone := q.upper_monotone
  zero := q.zero
  net := q.net
  physical_range := q.physical_range
  lower_absent := q.lower_absent
  upper_absent := q.upper_absent
  lower_support := q.lower_support
  upper_support := q.upper_support
  trace_zero := q.trace_zero

def receipts_enlarge (r : ObservedContinuation μ ℱ A N n V Λ J) (q : r.CausalReceipts) :
    (observed_enlarge hle r).CausalReceipts where
  emit := q.emit
  progressive H := (q.progressive H).mono (prod_le_prod (prod_le_prod (hle H))) le_rfl
  actual := q.actual

variable {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (hB' : BrownianFiltration μ ℱ' B)

def window_enlarge (r : ObservedContinuation μ ℱ A N n V Λ J) {H : ℝ≥0}
    (w : r.EquationWindow hB H) : (observed_enlarge hle r).EquationWindow hB' H where
  time := w.time
  stopping t := hle t _ (w.stopping t)
  time_le := w.time_le
  drift := w.drift
  drift_predictable a := (w.drift_predictable a).mono (predictable_mono hle)
  drift_square a := memLp_of_memLp_trim (predictable_mono hle) (by
    rw [predMeasure_trim hle]
    exact w.drift_square a)
  rows a i := enlargeRow hle H (w.rows a i)
  drift_native := w.drift_native
  rows_native := by
    have hc := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      ae_ae_of_ae_predMeasure (ℱ := ℱ')
        ((Lp.stronglyMeasurable (enlargeScalar hle H (w.rows a i j))).measurableSet_eq_fun
          ((Lp.stronglyMeasurable (w.rows a i j)).mono (predictable_mono hle)))
        (enlargeScalar_ae hle H (w.rows a i j))
    filter_upwards [w.rows_native, hc] with ω hn hc
    filter_upwards [hn,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hc a i)] with t hn hc
    intro a i j
    exact (hc a i j).trans (hn a i j)
  equation := by
    filter_upwards [w.equation,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ rowCont_enlarge hB hB' hle H (w.rows a i)]
      with ω he hr
    intro a t ht
    change r.path a (min t (w.time ω)) ω = _
    convert he a t ht using 1
    congr 1
    funext i
    exact hr a i t

/-- **A complete experiment on a larger filtration.** -/
def completeExperiment_enlarge
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB' where
  observed := observed_enlarge hle E.observed
  admitted := E.admitted
  equations := {
    window := fun k ↦ window_enlarge hle hB' E.observed (E.equations.window k)
    coverage := E.equations.coverage }
  normal := normal_enlarge hle E.observed E.normal
  receipts := receipts_enlarge hle E.observed E.receipts

theorem floorOnly_enlarge
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E) :
    A674GeneralNoise.FloorOnly (completeExperiment_enlarge hle hB' E) :=
  ⟨floor.activity, floor.upper, floor.links, floor.values⟩

end Enlarge

section Modify
variable {B' : J → ℝ≥0 → Ω → ℝ} (hB' : BrownianFiltration μ ℱ B')
  (hmod : ∀ j t, B' j t =ᵐ[μ] B j t)

def window_modify (r : ObservedContinuation μ ℱ A N n V Λ J) {H : ℝ≥0}
    (w : r.EquationWindow hB H) : r.EquationWindow hB' H where
  time := w.time
  stopping := w.stopping
  time_le := w.time_le
  drift := w.drift
  drift_predictable := w.drift_predictable
  drift_square := w.drift_square
  rows := w.rows
  drift_native := w.drift_native
  rows_native := w.rows_native
  equation := by
    filter_upwards [w.equation, ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
      rowCont_modify hB hB' hmod H (w.rows a i)] with ω he hr
    intro a t ht
    convert he a t ht using 2
    funext i
    exact hr a i t

/-- **A complete experiment read against indistinguishable sources.** -/
def completeExperiment_modify
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB' where
  observed := E.observed
  admitted := E.admitted
  equations := {
    window := fun k ↦ window_modify hB' hmod E.observed (E.equations.window k)
    coverage := E.equations.coverage }
  normal := E.normal
  receipts := E.receipts

theorem floorOnly_modify
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E) :
    A674GeneralNoise.FloorOnly (completeExperiment_modify hB' hmod E) :=
  ⟨floor.activity, floor.upper, floor.links, floor.values⟩

end Modify

end
end MindFormal.A914PrimitiveLaw
