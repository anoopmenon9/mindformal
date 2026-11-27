import MindFormal.Tools.A699Shared.ReflectedStop
import MindFormal.Tools.A699Shared.CalibratedInverse
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*}

/-- The calibrated physical path stopped at awareness or the horizon.
The inverse map constructs it from the original reflected Brownian path.
Only the stopped comparison is frozen, never the native activity. -/
def calibratedStopped (ν χ α T x₀ : ℝ) (H : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun s ↦ W s ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  calibratedInverse ν χ T (reflectedStopped (calibratedTransform ν χ T x₀)
    (calibratedLength ν χ T α) H W hc t ω)

def calibratedStoppedPush (ν χ α T x₀ : ℝ) (H : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun s ↦ W s ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  χ * reflectedStoppedPush (calibratedTransform ν χ T x₀)
    (calibratedLength ν χ T α) H W hc t ω

theorem calibrated_entering_range {ν χ α T x₀ : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hx : x₀ ∈ Icc 0 α) :
    calibratedTransform ν χ T x₀ ∈ Icc 0 (calibratedLength ν χ T α) := by
  have hm := (calibrated_transform_strictMono hν hα hχ hT).monotoneOn
  constructor
  · simpa only [calibrated_transform_zero] using hm ⟨le_rfl, hα⟩ hx hx.1
  · exact hm hx ⟨hα, le_rfl⟩ hx.2

variable {ν χ α T x₀ : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
  (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) (hx : x₀ ∈ Icc 0 α)
  (H : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun s ↦ W s ω)

include hν hα hχ hT hx

theorem calibratedStopped_range (t : ℝ≥0) (ω : Ω) :
    calibratedStopped ν χ α T x₀ H W hc t ω ∈ Icc 0 α := by
  have hz := calibrated_entering_range hν hα hχ hT hx
  exact (calibrated_inverse_range hν hα hχ hT
    (reflectedStopped_range hz.1 hz.2 H W hc t ω)).1

theorem calibratedStopped_transform (t : ℝ≥0) (ω : Ω) :
    calibratedTransform ν χ T (calibratedStopped ν χ α T x₀ H W hc t ω) =
      reflectedStopped (calibratedTransform ν χ T x₀) (calibratedLength ν χ T α)
        H W hc t ω := by
  have hz := calibrated_entering_range hν hα hχ hT hx
  exact (calibrated_inverse_range hν hα hχ hT
    (reflectedStopped_range hz.1 hz.2 H W hc t ω)).2

theorem calibratedStopped_continuous (ω : Ω) :
    Continuous fun t ↦ calibratedStopped ν χ α T x₀ H W hc t ω :=
  (calibrated_inverse_smooth ν χ T).continuous.comp
    (reflectedStopped_continuous (calibrated_entering_range hν hα hχ hT hx).1 H W hc ω)

theorem calibratedStopped_zero (ω : Ω) :
    calibratedStopped ν χ α T x₀ H W hc 0 ω = x₀ := by
  unfold calibratedStopped
  rw [reflectedStopped_zero (calibrated_entering_range hν hα hχ hT hx).1]
  exact calibrated_inverse_transform hν (calibrated_margin hν.le hα hχ).1
    (calibrated_variance_pos hν.le hα hχ hT hx)

theorem calibratedStoppedPush_zero (ω : Ω) :
    calibratedStoppedPush ν χ α T x₀ H W hc 0 ω = 0 := by
  unfold calibratedStoppedPush
  rw [reflectedStoppedPush_zero (calibrated_entering_range hν hα hχ hT hx).1, mul_zero]

theorem calibratedStoppedPush_continuous (ω : Ω) :
    Continuous fun t ↦ calibratedStoppedPush ν χ α T x₀ H W hc t ω :=
  (reflectedStoppedPush_continuous (calibrated_entering_range hν hα hχ hT hx).1
    H W hc ω).const_mul χ

theorem calibratedStoppedPush_floor (ω : Ω) :
    MonotoneOn (fun t ↦ calibratedStoppedPush ν χ α T x₀ H W hc t ω) (Icc 0 H) ∧
    ∀ a b : ℝ≥0, a ≤ b → b ≤ H →
      (∀ t ∈ Icc a b, 0 < calibratedStopped ν χ α T x₀ H W hc t ω) →
        calibratedStoppedPush ν χ α T x₀ H W hc a ω =
          calibratedStoppedPush ν χ α T x₀ H W hc b ω := by
  have hz := calibrated_entering_range hν hα hχ hT hx
  have hχp := (calibrated_margin hν.le hα hχ).1
  have hf := reflectedStoppedPush_floor hz.1 H W hc (l := calibratedLength ν χ T α) ω
  constructor
  · intro a ha b hb hab
    exact mul_le_mul_of_nonneg_left (hf.1 ha hb hab) hχp.le
  · intro a b hab hb hp
    apply congrArg (χ * ·)
    apply hf.2 a b hab hb
    intro t ht
    have hr := reflectedStopped_range hz.1 hz.2 H W hc t ω
    apply lt_of_le_of_ne hr.1
    intro he
    have hh := hp t ht
    unfold calibratedStopped at hh
    rw [← he, calibrated_inverse_zero hν hχp T] at hh
    exact lt_irrefl _ hh

variable [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

theorem calibratedStopped_adapted (ha : StronglyAdapted ℱ W) :
    StronglyAdapted ℱ (calibratedStopped ν χ α T x₀ H W hc) := by
  intro t
  exact (calibrated_inverse_smooth ν χ T).continuous.comp_stronglyMeasurable
    (reflectedStopped_adapted (calibrated_entering_range hν hα hχ hT hx).1 H W hc ha t)

theorem calibratedStoppedPush_adapted (ha : StronglyAdapted ℱ W) :
    StronglyAdapted ℱ (calibratedStoppedPush ν χ α T x₀ H W hc) := by
  intro t
  exact (reflectedStoppedPush_adapted (calibrated_entering_range hν hα hχ hT hx).1
    H W hc ha t).const_mul χ

end
end MindFormal.A699Shared
