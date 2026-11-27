import MindFormal.Tools.A897RecallCompletion.MeasurePreservingIto
import MindFormal.Run.A674GeneralNoise.Continuation
import MindFormal.Tools.A881RecallReports.HiddenBit

set_option linter.style.header false

/-! Complete native experiments on a measure-preserving ground. The native
stopped equations, regulators, receipts and both clocks are transported. -/
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8

namespace MindFormal.A897RecallCompletion
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open GroupsWorld ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω Ω' A J : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  [Fintype A] [Finite J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {f : Ω' → Ω} {hB : BrownianFiltration μ ℱ B}

def observed_pullback (r : ObservedContinuation μ ℱ A N n V Λ J)
    (hf : MeasurePreserving f ν μ) :
    ObservedContinuation ν (pullFiltration ℱ f hf.measurable) A N n V Λ J where
  member := r.member
  pause_positive := r.pause_positive
  release a ω := r.release a (f ω)
  release_measurable a := (r.release_measurable a).comp (pull_measurable hf.measurable 0)
  pulseRemaining a ω := r.pulseRemaining a (f ω)
  pulse_measurable a := (r.pulse_measurable a).comp (pull_measurable hf.measurable 0)
  path a t ω := r.path a t (f ω)
  adapted a t := (r.adapted a t).comp_measurable (pull_measurable hf.measurable t)
  continuous a ω := r.continuous a (f ω)
  physical := hf.quasiMeasurePreserving.ae r.physical
  push a t ω := r.push a t (f ω)
  push_adapted a t := (r.push_adapted a t).comp_measurable (pull_measurable hf.measurable t)
  push_continuous a ω := r.push_continuous a (f ω)
  input t ω := r.input t (f ω)
  input_progressive H := by
    have hm := r.input_progressive H
    have hp := pull_measurable (ℱ := ℱ) hf.measurable H
    let sourceInfo := pullFiltration ℱ f hf.measurable H
    let : MeasurableSpace Ω := ℱ H
    let : MeasurableSpace Ω' := sourceInfo
    exact hm.comp_measurable (measurable_fst.prodMk (hp.comp measurable_snd))
  input_locallyBounded := hf.quasiMeasurePreserving.ae r.input_locallyBounded
  input_nonnegative t ω := r.input_nonnegative t (f ω)
  input_sensed t ω a i := r.input_sensed t (f ω) a i

omit [Finite J] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- The entire pair of carried IV/V records agrees at every point, including
ties, tangencies and inherited refractory releases. -/
theorem records_pullback (r : ObservedContinuation μ ℱ A N n V Λ J)
    (hf : MeasurePreserving f ν μ) (H : ℝ≥0) (ω : Ω') (a : A) :
    (observed_pullback r hf).records H ω a = r.records H (f ω) a := rfl

omit [Finite J] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem rawMode_pullback (r : ObservedContinuation μ ℱ A N n V Λ J)
    (hf : MeasurePreserving f ν μ) (t : ℝ≥0) (ω : Ω') :
    (observed_pullback r hf).rawMode t ω = r.rawMode t (f ω) := rfl

def normal_pullback (r : ObservedContinuation μ ℱ A N n V Λ J)
    (q : r.NormalPush) (hf : MeasurePreserving f ν μ) :
    (observed_pullback r hf).NormalPush where
  range := q.range
  lower a t ω := q.lower a t (f ω)
  upper a t ω := q.upper a t (f ω)
  lower_adapted a t := (q.lower_adapted a t).comp_measurable (pull_measurable hf.measurable t)
  upper_adapted a t := (q.upper_adapted a t).comp_measurable (pull_measurable hf.measurable t)
  lower_continuous a ω := q.lower_continuous a (f ω)
  upper_continuous a ω := q.upper_continuous a (f ω)
  lower_monotone := hf.quasiMeasurePreserving.ae q.lower_monotone
  upper_monotone := hf.quasiMeasurePreserving.ae q.upper_monotone
  zero := hf.quasiMeasurePreserving.ae q.zero
  net := hf.quasiMeasurePreserving.ae q.net
  physical_range := hf.quasiMeasurePreserving.ae q.physical_range
  lower_absent := hf.quasiMeasurePreserving.ae q.lower_absent
  upper_absent := hf.quasiMeasurePreserving.ae q.upper_absent
  lower_support := hf.quasiMeasurePreserving.ae q.lower_support
  upper_support := hf.quasiMeasurePreserving.ae q.upper_support
  trace_zero := hf.quasiMeasurePreserving.ae q.trace_zero

def receipts_pullback (r : ObservedContinuation μ ℱ A N n V Λ J)
    (q : r.CausalReceipts) (hf : MeasurePreserving f ν μ) :
    (observed_pullback r hf).CausalReceipts where
  emit t history ω := q.emit t history (f ω)
  progressive H := by
    have hm := q.progressive H
    have hp := pull_measurable (ℱ := ℱ) hf.measurable H
    let sourceInfo := pullFiltration ℱ f hf.measurable H
    let : MeasurableSpace Ω := ℱ H
    let : MeasurableSpace Ω' := sourceInfo
    exact hm.comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (hp.comp (measurable_snd.comp measurable_snd))))
  actual t ω := q.actual t (f ω)

def window_pullback (r : ObservedContinuation μ ℱ A N n V Λ J)
    (hf : MeasurePreserving f ν μ) {H : ℝ≥0} (w : r.EquationWindow hB H) :
    (observed_pullback r hf).EquationWindow (pull_brownian hB hf) H where
  time ω := w.time (f ω)
  stopping t := ⟨{ω | (w.time ω : WithTop ℝ≥0) ≤ t}, w.stopping t, rfl⟩
  time_le ω := w.time_le (f ω)
  drift a := w.drift a ∘ pullPoint f
  drift_predictable a := (w.drift_predictable a).comp_measurable
    (pullPoint_predictable hf.measurable)
  drift_square a := (w.drift_square a).comp_measurePreserving (pullPoint_preserving hf H)
  rows a i := pullRow hf H (w.rows a i)
  drift_native := hf.quasiMeasurePreserving.ae w.drift_native
  rows_native := by
    have hc := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      ae_ae_of_ae_predMeasure (ℱ := pullFiltration ℱ f hf.measurable)
        ((Lp.stronglyMeasurable (pullScalar hf H (w.rows a i j))).measurableSet_eq_fun
          ((Lp.stronglyMeasurable (w.rows a i j)).comp_measurable
            (pullPoint_predictable hf.measurable)))
        (pullScalar_ae hf H (w.rows a i j))
    filter_upwards [hf.quasiMeasurePreserving.ae w.rows_native, hc] with ω hn hc
    filter_upwards [hn,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hc a i)] with t hn hc
    intro a i j
    exact (hc a i j).trans (hn a i j)
  equation := by
    filter_upwards [hf.quasiMeasurePreserving.ae w.equation,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ rowCont_pull hB hf H (w.rows a i)]
      with ω he hr
    intro a t ht
    change r.path a (min t (w.time (f ω))) (f ω) = _
    convert he a t ht using 1
    congr 1
    funext i
    exact hr a i t

def completeExperiment_pullback (E : CompleteExperiment (A := A)
    (N := N) (n := n) (V := V) (Λ := Λ) hB) (hf : MeasurePreserving f ν μ) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
      (pull_brownian hB hf) where
  observed := observed_pullback E.observed hf
  admitted := E.admitted
  equations := {
    window := fun k ↦ window_pullback E.observed hf (E.equations.window k)
    coverage := hf.quasiMeasurePreserving.ae E.equations.coverage }
  normal := normal_pullback E.observed E.normal hf
  receipts := receipts_pullback E.observed E.receipts hf

theorem floorOnly_pullback (E : CompleteExperiment (A := A)
    (N := N) (n := n) (V := V) (Λ := Λ) hB) (hf : MeasurePreserving f ν μ)
    (floor : A674GeneralNoise.FloorOnly E) :
    A674GeneralNoise.FloorOnly (completeExperiment_pullback E hf) :=
  ⟨floor.activity, floor.upper, floor.links, floor.values⟩

omit [Finite J] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- The entire offer record, including raw input and both native clocks,
is the pullback of the original record, pointwise rather than only a.e. -/
theorem offerRecord_pullback (r : ObservedContinuation μ ℱ A N n V Λ J)
    (hf : MeasurePreserving f ν μ) {Mark : Type*} [MeasurableSpace Mark]
    (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool) (ω : Ω') :
    (observed_pullback r hf).offerRecord (entry ∘ f) (exit ∘ f) (marks ∘ f)
      entryBefore deadlineClosed ω =
    r.offerRecord entry exit marks entryBefore deadlineClosed (f ω) := rfl

def completeExperiment_pullback_fst (E : CompleteExperiment (A := A)
    (N := N) (n := n) (V := V) (Λ := Λ) hB) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
      (pull_brownian hB (show MeasurePreserving (Prod.fst : Ω × Bool → Ω)
        (A881RecallReports.hiddenLaw μ) μ from measurePreserving_fst)) :=
  completeExperiment_pullback E measurePreserving_fst

end
end MindFormal.A897RecallCompletion
