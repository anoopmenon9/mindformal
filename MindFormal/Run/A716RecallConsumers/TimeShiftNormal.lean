/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.TimeShiftObserved

/-! The original normal regulator increments at deterministic entry. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {r : ObservedContinuation μ ℱ A N n V Λ J}

def elapsedNormal (p : r.NormalPush) (s : ℝ≥0) : (elapsedObserved r s).NormalPush where
  range := p.range
  lower a t ω := p.lower a (s + t) ω - p.lower a s ω
  upper a t ω := p.upper a (s + t) ω - p.upper a s ω
  lower_adapted a t := ((p.lower_adapted a (s + t)).sub
    ((p.lower_adapted a s).mono (ℱ.mono le_self_add)))
  upper_adapted a t := ((p.upper_adapted a (s + t)).sub
    ((p.upper_adapted a s).mono (ℱ.mono le_self_add)))
  lower_continuous a ω := ((p.lower_continuous a ω).comp
    (continuous_const.add continuous_id)).sub continuous_const
  upper_continuous a ω := ((p.upper_continuous a ω).comp
    (continuous_const.add continuous_id)).sub continuous_const
  lower_monotone := by
    filter_upwards [p.lower_monotone] with ω h a i u v huv
    exact sub_le_sub_right (h a i (add_le_add le_rfl huv)) _
  upper_monotone := by
    filter_upwards [p.upper_monotone] with ω h a i u v huv
    exact sub_le_sub_right (h a i (add_le_add le_rfl huv)) _
  zero := .of_forall fun ω a ↦ by simp only [add_zero, sub_self, and_self]
  net := by
    filter_upwards [p.net] with ω h a t
    rw [elapsedObserved_push, h a (s + t), h a s]
    abel
  physical_range := by
    filter_upwards [p.physical_range] with ω h a t
    rw [elapsedObserved_path]
    exact h a (s + t)
  lower_absent := by
    filter_upwards [p.lower_absent] with ω h a i hi t
    simp only [Pi.sub_apply, h a i hi, sub_self]
  upper_absent := by
    filter_upwards [p.upper_absent] with ω h a i hi t
    simp only [Pi.sub_apply, h a i hi, sub_self]
  lower_support := by
    filter_upwards [p.lower_support] with ω h a i b hi u v huv hp
    have he := h a i b hi (s + u) (s + v) (add_le_add le_rfl huv) (by
      intro q hq
      have hs : s ≤ q := le_self_add.trans hq.1
      have hq' : q - s ∈ Icc u v :=
        ⟨(le_tsub_iff_right hs).2 (by simpa only [add_comm] using hq.1),
          (tsub_le_iff_right).2 (by simpa only [add_comm] using hq.2)⟩
      have hh := hp (q - s) hq'
      rw [elapsedObserved_path, add_tsub_cancel_of_le hs] at hh
      exact hh)
    exact congrArg (fun x ↦ x - p.lower a s ω i) he
  upper_support := by
    filter_upwards [p.upper_support] with ω h a i b hi u v huv hp
    have he := h a i b hi (s + u) (s + v) (add_le_add le_rfl huv) (by
      intro q hq
      have hs : s ≤ q := le_self_add.trans hq.1
      have hq' : q - s ∈ Icc u v :=
        ⟨(le_tsub_iff_right hs).2 (by simpa only [add_comm] using hq.1),
          (tsub_le_iff_right).2 (by simpa only [add_comm] using hq.2)⟩
      have hh := hp (q - s) hq'
      rw [elapsedObserved_path, add_tsub_cancel_of_le hs] at hh
      exact hh)
    exact congrArg (fun x ↦ x - p.upper a s ω i) he
  trace_zero := by
    filter_upwards [p.trace_zero] with ω h a t i l
    simp only [elapsedObserved_push, Pi.sub_apply, h, sub_self]

end
end MindFormal.A716RecallConsumers
