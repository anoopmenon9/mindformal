import MindFormal.Tools.A699Shared.CutProgressive
import MindFormal.Run.A699Shared.CutRecords
import MindFormal.Run.A699Shared.OnsetRelease
set_option linter.style.header false
set_option maxSynthPendingDepth 8

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

def cutRelease (τ : Ω → ℝ≥0) (a : A) (ω : Ω) (c : Bool) : ℝ≥0 :=
  RetainedClock.remainingRelease (τ ω) ((r.member a).pause c) (r.release a ω c)
    (actionPast (τ ω) (r.records (τ ω) ω a c).val)

def cutPulse (τ : Ω → ℝ≥0) (a : A) (ω : Ω) : Fin (N a) → ℝ≥0 :=
  RetainedClock.remainingPulse (τ ω) ((r.member a).pause true) (r.pulseRemaining a ω)
    (actionPast (τ ω) (r.records (τ ω) ω a true).val)

theorem cut_pulse_measurable {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (a : A) :
    Measurable[hτ.measurableSpace] (cutPulse r τ a) := by
  have ht : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have hz := (isStoppingTime_const ℱ (0 : ℝ≥0)).measurableSpace_mono hτ
    (fun ω ↦ WithTop.coe_le_coe.mpr (show 0 ≤ τ ω from zero_le))
  rw [IsStoppingTime.measurableSpace_const] at hz
  have hr := (r.pulse_measurable a).mono hz le_rfl
  exact (RetainedClock.remainingPulse_joint_measurable ((r.member a).pause true)).comp
    (((measurable_coe_nnreal_real.comp ht).prodMk hr).prodMk
      (strict_cut_records_measurable r hτ a true))

/-- The actual elapsed observed continuation on the same samples and
the full stopping filtration. Its state, received stream and regulator
increments are translated originals; the two releases and old focus pulse
are computed from strict preparatory records. All local input bounds,
sensed coordinates and physical-state restrictions are inherited. The
native equation and record identities are proved separately, so this
constructor assumes neither a successful response nor a future kernel. -/
def cutObserved {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ObservedContinuation μ (cutFiltration hτ) A N n V Λ J where
  member := r.member
  pause_positive := r.pause_positive
  release := cutRelease r τ
  release_measurable a := by
    rw [cutFiltration_zero]
    have hr c := cut_release_measurable r hτ a c
    let : MeasurableSpace Ω := hτ.measurableSpace
    exact Measurable.of_eval hr
  pulseRemaining := cutPulse r τ
  pulse_measurable a := by
    rw [cutFiltration_zero]
    exact cut_pulse_measurable r hτ a
  path a t ω := r.path a (τ ω + t) ω
  adapted a := cut_adapted (r.adapted a) (r.continuous a) hτ
  continuous a ω := (r.continuous a ω).comp (continuous_const.add continuous_id)
  physical := by
    filter_upwards [r.physical] with ω hω a t using hω a (τ ω + t)
  push a t ω := r.push a (τ ω + t) ω - r.push a (τ ω) ω
  push_adapted a := by
    have hp := cut_adapted (r.push_adapted a) (r.push_continuous a) hτ
    intro t
    have h0 := (hp 0).mono ((cutFiltration hτ).mono (zero_le (a := t)))
    simpa only [add_zero, Pi.sub_def] using (hp t).sub h0
  push_continuous a ω :=
    ((r.push_continuous a ω).comp (continuous_const.add continuous_id)).sub continuous_const
  input t ω := r.input (τ ω + t) ω
  input_progressive := cut_progressive r.input_progressive hτ
  input_locallyBounded := by
    filter_upwards [r.input_locallyBounded] with ω hω H
    obtain ⟨U, hU⟩ := hω (τ ω + H)
    exact ⟨U, fun t ht ↦ hU (τ ω + t) (add_le_add le_rfl ht)⟩
  input_nonnegative t ω := r.input_nonnegative (τ ω + t) ω
  input_sensed t ω a i := r.input_sensed (τ ω + t) ω a i

end
end MindFormal.A699Shared
