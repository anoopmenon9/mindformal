import MindFormal.Run.GroupsWorld.CompleteNative

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J V Λ : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  [Fintype V] [Fintype Λ] {N n : ℕ} {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

/-- Relabel every person coordinate, including clocks, pending pulses,
original noise rows, normal pushes and every raw returned-input value. -/
def permuteObserved
    (r : ObservedContinuation μ ℱ A (fun _ ↦ N) (fun _ ↦ n)
      (fun _ ↦ V) (fun _ ↦ Λ) J) (σ : Equiv.Perm A) :
    ObservedContinuation μ ℱ A (fun _ ↦ N) (fun _ ↦ n)
      (fun _ ↦ V) (fun _ ↦ Λ) J where
  member a := r.member (σ a)
  pause_positive a := r.pause_positive (σ a)
  release a := r.release (σ a)
  release_measurable a := r.release_measurable (σ a)
  pulseRemaining a := r.pulseRemaining (σ a)
  pulse_measurable a := r.pulse_measurable (σ a)
  path a := r.path (σ a)
  adapted a := r.adapted (σ a)
  continuous a := r.continuous (σ a)
  physical := r.physical.mono fun ω h a t ↦ h (σ a) t
  push a := r.push (σ a)
  push_adapted a := r.push_adapted (σ a)
  push_continuous a := r.push_continuous (σ a)
  input t ω a := r.input t ω (σ a)
  input_progressive H := by
    have hi := r.input_progressive H
    let : MeasurableSpace Ω := ℱ H
    apply Measurable.stronglyMeasurable
    exact Measurable.of_eval fun a ↦
      (measurable_pi_apply (σ a)).comp hi.measurable
  input_locallyBounded := r.input_locallyBounded.mono fun ω h H ↦ by
    obtain ⟨U,hU⟩ := h H
    refine ⟨max U 0,fun t ht ↦ ?_⟩
    apply (pi_norm_le_iff_of_nonneg (le_max_right U 0)).2
    intro a
    exact (norm_le_pi_norm (r.input t ω) (σ a)).trans ((hU t ht).trans (le_max_left U 0))
  input_nonnegative t ω a := r.input_nonnegative t ω (σ a)
  input_sensed t ω a := r.input_sensed t ω (σ a)

@[simp] theorem permute_records
    (r : ObservedContinuation μ ℱ A (fun _ ↦ N) (fun _ ↦ n)
      (fun _ ↦ V) (fun _ ↦ Λ) J) (σ : Equiv.Perm A)
    (H : ℝ≥0) (ω : Ω) (a : A) :
    (permuteObserved r σ).records H ω a = r.records H ω (σ a) := rfl

@[simp] theorem permute_rawMode
    (r : ObservedContinuation μ ℱ A (fun _ ↦ N) (fun _ ↦ n)
      (fun _ ↦ V) (fun _ ↦ Λ) J) (σ : Equiv.Perm A)
    (t : ℝ≥0) (ω : Ω) (a : A) :
    (permuteObserved r σ).rawMode t ω a = r.rawMode t ω (σ a) := rfl

variable [IsProbabilityMeasure μ] [Countable J] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}

def permuteComplete
    (E : CompleteExperiment (A := A) (N := fun _ ↦ N) (n := fun _ ↦ n)
      (V := fun _ ↦ V) (Λ := fun _ ↦ Λ) hB) (σ : Equiv.Perm A) :
    CompleteExperiment (A := A) (N := fun _ ↦ N) (n := fun _ ↦ n)
      (V := fun _ ↦ V) (Λ := fun _ ↦ Λ) hB where
  observed := permuteObserved E.observed σ
  admitted a := E.admitted (σ a)
  equations := {
    window := fun k ↦ {
      time := (E.equations.window k).time
      stopping := (E.equations.window k).stopping
      time_le := (E.equations.window k).time_le
      drift a := (E.equations.window k).drift (σ a)
      drift_predictable a := (E.equations.window k).drift_predictable (σ a)
      drift_square a := (E.equations.window k).drift_square (σ a)
      rows a := (E.equations.window k).rows (σ a)
      drift_native := (E.equations.window k).drift_native.mono fun ω h ↦
        h.mono fun t ht a ↦ ht (σ a)
      rows_native := (E.equations.window k).rows_native.mono fun ω h ↦
        h.mono fun t ht a ↦ ht (σ a)
      equation := (E.equations.window k).equation.mono fun ω h a ↦ h (σ a) }
    coverage := E.equations.coverage }
  normal := {
    range a := E.normal.range (σ a)
    lower a := E.normal.lower (σ a)
    upper a := E.normal.upper (σ a)
    lower_adapted a := E.normal.lower_adapted (σ a)
    upper_adapted a := E.normal.upper_adapted (σ a)
    lower_continuous a := E.normal.lower_continuous (σ a)
    upper_continuous a := E.normal.upper_continuous (σ a)
    lower_monotone := E.normal.lower_monotone.mono fun ω h a ↦ h (σ a)
    upper_monotone := E.normal.upper_monotone.mono fun ω h a ↦ h (σ a)
    zero := E.normal.zero.mono fun ω h a ↦ h (σ a)
    net := E.normal.net.mono fun ω h a ↦ h (σ a)
    physical_range := E.normal.physical_range.mono fun ω h a ↦ h (σ a)
    lower_absent := E.normal.lower_absent.mono fun ω h a ↦ h (σ a)
    upper_absent := E.normal.upper_absent.mono fun ω h a ↦ h (σ a)
    lower_support := E.normal.lower_support.mono fun ω h a ↦ h (σ a)
    upper_support := E.normal.upper_support.mono fun ω h a ↦ h (σ a)
    trace_zero := E.normal.trace_zero.mono fun ω h a ↦ h (σ a) }
  receipts := {
    emit := fun t h ω a ↦ E.receipts.emit t (fun b ↦ h (σ.symm b)) ω (σ a)
    progressive := fun H ↦ by
      have hi := E.receipts.progressive H
      let : MeasurableSpace Ω := ℱ H
      have hh : Measurable (fun p : ActionHistories A (fun _ ↦ N) ↦
          fun b ↦ p (σ.symm b)) :=
        Measurable.of_eval fun b ↦ measurable_pi_apply (σ.symm b)
      have hm := hi.comp
        (measurable_fst.prodMk ((hh.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
      exact Measurable.of_eval fun a ↦ (measurable_pi_apply (σ a)).comp hm
    actual := fun t ω ↦ by
      funext a
      change E.observed.input t ω (σ a) = _
      rw [E.receipts.actual]
      congr 1
      funext b
      simp only [permute_records,Equiv.apply_symm_apply] }

abbrev FullMarketRecord (A : Type*) (N n : ℕ) (V Λ : Type*) :=
  (NativePathSpace A (fun _ ↦ N) (fun _ ↦ n) (fun _ ↦ V) (fun _ ↦ Λ) ×
    NativePathSpace A (fun _ ↦ N) (fun _ ↦ n) (fun _ ↦ V) (fun _ ↦ Λ)) ×
    (NativeWindowCode A (fun _ ↦ N) × (ℝ≥0 → GroupInput A (fun _ ↦ N)))

def fullMarketRecord
    (r : ObservedContinuation μ ℱ A (fun _ ↦ N) (fun _ ↦ n)
      (fun _ ↦ V) (fun _ ↦ Λ) J) (ω : Ω) : FullMarketRecord A N n V Λ :=
  ((r.pathCode ω,r.pushCode ω),(r.windowCode ω,fun t ↦ r.input t ω))

omit [IsProbabilityMeasure μ] [Countable J] in
theorem measurable_fullMarketRecord
    (r : ObservedContinuation μ ℱ A (fun _ ↦ N) (fun _ ↦ n)
      (fun _ ↦ V) (fun _ ↦ Λ) J) : Measurable (fullMarketRecord r) := by
  apply (r.measurable_pathCode.prodMk r.measurable_pushCode).prodMk
  apply r.measurable_windowCode.prodMk
  exact Measurable.of_eval fun t ↦
    ((measurable_progressive_joint r.input_progressive).comp
      (measurable_const.prodMk measurable_id))

def permuteRecord (σ : Equiv.Perm A) (z : FullMarketRecord A N n V Λ) :
    FullMarketRecord A N n V Λ :=
  ((fun a ↦ z.1.1 (σ a),fun a ↦ z.1.2 (σ a)),
    (fun k a ↦ z.2.1 k (σ a),fun t a ↦ z.2.2 t (σ a)))

omit [IsProbabilityMeasure μ] [Countable J] in
theorem fullMarketRecord_permute
    (r : ObservedContinuation μ ℱ A (fun _ ↦ N) (fun _ ↦ n)
      (fun _ ↦ V) (fun _ ↦ Λ) J) (σ : Equiv.Perm A) :
    fullMarketRecord (permuteObserved r σ) = permuteRecord σ ∘ fullMarketRecord r := rfl

omit [Countable J] in
/-- A controlled channel may inspect this entire record, including all
future probes and returns. Its printed anonymity is imposed on the
instrument, and native covariance is proved by permuting the experiment. -/
theorem anonymous_complete_law {Y : Type*} [MeasurableSpace Y]
    (E : CompleteExperiment (A := A) (N := fun _ ↦ N) (n := fun _ ↦ n)
      (V := fun _ ↦ V) (Λ := fun _ ↦ Λ) hB) (σ : Equiv.Perm A)
    (channel : FullMarketRecord A N n V Λ → Y)
    (hanon : ∀ z,channel (permuteRecord σ z)=channel z) :
    μ.map (channel ∘ fullMarketRecord (permuteComplete E σ).observed) =
      μ.map (channel ∘ fullMarketRecord E.observed) := by
  congr 1
  funext ω
  change channel (fullMarketRecord (permuteObserved E.observed σ) ω) = _
  rw [fullMarketRecord_permute]
  exact hanon _

end
end MindFormal.A617Market
