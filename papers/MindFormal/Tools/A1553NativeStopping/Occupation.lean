/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Martingale.Basic

set_option linter.style.header false

/-! Terminal expectations and stopped occupation on a jointly measurable family.
All integrals are taken before stopping, so terminal initial states have zero occupation. -/

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- A real Borel function with a uniform bound. -/
abbrev BoundedBorel (S : Type*) [MeasurableSpace S] :=
  {f : S → ℝ // Measurable f ∧ ∃ C : ℝ≥0, ∀ x, ‖f x‖ ≤ C}

variable {S W L : Type*} [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace L]

/-- A jointly measurable state path, stopping duration and terminal record. -/
structure StoppedFamily (S W L : Type*) [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace L]
    (H : ℝ≥0) where
  state : (S × W) × ℝ → S
  state_measurable : Measurable state
  duration : S × W → ℝ
  duration_measurable : Measurable duration
  duration_mem : ∀ u, duration u ∈ Icc (0 : ℝ) H
  record : S × W → L
  record_measurable : Measurable record

namespace StoppedFamily

variable {H : ℝ≥0} (P : StoppedFamily S W L H) (ν : Measure W) [IsProbabilityMeasure ν]

/-- Integrand of one occupation, extended by zero on and after the closed stop. -/
def running (f : BoundedBorel S) (u : S × W) (t : ℝ) : ℝ :=
  if t < P.duration u then f.val (P.state (u, t)) else 0

theorem running_measurable (f : BoundedBorel S) :
    Measurable (fun v : (S × W) × ℝ ↦ P.running f v.1 v.2) :=
  Measurable.ite (measurableSet_lt measurable_snd (P.duration_measurable.comp measurable_fst))
    (f.property.1.comp P.state_measurable) measurable_const

theorem norm_running_le (f : BoundedBorel S) {C : ℝ≥0} (hC : ∀ x, ‖f.val x‖ ≤ C)
    (u : S × W) (t : ℝ) : ‖P.running f u t‖ ≤ C := by
  by_cases ht : t < P.duration u
  · simpa [running, ht] using hC (P.state (u, t))
  · simp [running, ht]

/-- The actual accumulated occupation until the closed stop. -/
def total (f : BoundedBorel S) (u : S × W) : ℝ :=
  ∫ t in Ioc (0 : ℝ) H, P.running f u t

theorem total_measurable (f : BoundedBorel S) : Measurable (P.total f) :=
  (P.running_measurable f).stronglyMeasurable.integral_prod_right'.measurable

theorem norm_total_le (f : BoundedBorel S) {C : ℝ≥0} (hC : ∀ x, ‖f.val x‖ ≤ C)
    (u : S × W) : ‖P.total f u‖ ≤ (H : ℝ) * C := by
  let timeLaw : Measure ℝ := volume.restrict (Ioc 0 (H : ℝ))
  have hTimeLaw : timeLaw.real univ = H := by
    simp [timeLaw, measureReal_def, Real.volume_Ioc]
  have : IsFiniteMeasure timeLaw := ⟨by simp [timeLaw, Real.volume_Ioc]⟩
  simpa only [total, hTimeLaw, mul_comm (C : ℝ)] using
    (norm_integral_le_of_norm_le_const (μ := timeLaw) (.of_forall (P.norm_running_le f hC u)))

/-- The terminal-reward solution, with no ongoing source. -/
def reward (g : BoundedBorel L) : BoundedBorel S := by
  refine ⟨fun x ↦ ∫ w, g.val (P.record (x, w)) ∂ν, ⟨?_, ?_⟩⟩
  · exact (g.property.1.comp P.record_measurable).stronglyMeasurable.integral_prod_right'.measurable
  · obtain ⟨C, hC⟩ := g.property.2
    exact ⟨C, fun x ↦ by
      simpa using norm_integral_le_of_norm_le_const (μ := ν)
        (.of_forall fun w ↦ hC (P.record (x, w)))⟩

/-- The zero-terminal-reward solution with bounded Borel source. -/
def occupation (f : BoundedBorel S) : BoundedBorel S := by
  refine ⟨fun x ↦ ∫ w, P.total f (x, w) ∂ν, ⟨?_, ?_⟩⟩
  · exact (P.total_measurable f).stronglyMeasurable.integral_prod_right'.measurable
  · obtain ⟨C, hC⟩ := f.property.2
    exact ⟨H * C, fun x ↦ by
      simpa using norm_integral_le_of_norm_le_const (μ := ν)
        (.of_forall fun w ↦ P.norm_total_le f hC (x, w))⟩

theorem norm_occupation_le (f : BoundedBorel S) {C : ℝ≥0} (hC : ∀ x, ‖f.val x‖ ≤ C)
    (x : S) : ‖(P.occupation ν f).val x‖ ≤ (H : ℝ) * C := by
  simpa [occupation] using norm_integral_le_of_norm_le_const (μ := ν)
    (.of_forall fun w ↦ P.norm_total_le f hC (x, w))

theorem occupation_terminal (f : BoundedBorel S) {x : S}
    (hx : ∀ w, P.duration (x, w) = 0) : (P.occupation ν f).val x = 0 := by
  change (∫ w, P.total f (x, w) ∂ν) = 0
  have h (w : W) : P.total f (x, w) = 0 := by
    rw [total]
    apply setIntegral_congr_fun measurableSet_Ioc
      (g := 0) (fun t ht ↦ ?_) |>.trans (by simp)
    simp [running, hx w, ht.1.not_gt]
  simp [h]

theorem reward_terminal (g : BoundedBorel L) {x : S} {r : L}
    (hx : ∀ w, P.record (x, w) = r) : (P.reward ν g).val x = g.val r := by
  simp [reward, hx]

end StoppedFamily
end
end MindFormal.A1553NativeStopping
