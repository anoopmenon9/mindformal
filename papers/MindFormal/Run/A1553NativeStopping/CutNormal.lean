/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A699Shared.CutObserved
import MindFormal.Run.A699Shared.CutReflection

set_option linter.style.header false

/-! Translation of the actual wall regulators through a bounded or unbounded finite cut. -/

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {r : ObservedContinuation μ ℱ A N n V Λ J}
  {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))

private theorem adapted_cut_sub {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X : ℝ≥0 → Ω → E}
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun t ↦ X t ω) :
    StronglyAdapted (cutFiltration hτ) (fun t ω ↦ X (τ ω + t) ω - X (τ ω) ω) := by
  intro t
  have hX := cut_adapted ha hc hτ
  have h0 := (hX 0).mono ((cutFiltration hτ).mono (zero_le (a := t)))
  simpa only [add_zero, Pi.sub_def] using (hX t).sub h0

private theorem elapsed_Icc {s u v q : ℝ≥0} (hq : q ∈ Icc (s + u) (s + v)) :
    q - s ∈ Icc u v := by
  have hs : s ≤ q := le_self_add.trans hq.1
  exact ⟨(le_tsub_iff_right hs).2 (by simpa only [add_comm] using hq.1),
    tsub_le_iff_right.2 (by simpa only [add_comm] using hq.2)⟩

/-- The lower and upper finite-variation processes use increments of the original walls. -/
def cutNormal (p : r.NormalPush) : (cutObserved r hτ).NormalPush where
  range := p.range
  lower a t ω := p.lower a (τ ω + t) ω - p.lower a (τ ω) ω
  upper a t ω := p.upper a (τ ω + t) ω - p.upper a (τ ω) ω
  lower_adapted a := adapted_cut_sub hτ (p.lower_adapted a) (p.lower_continuous a)
  upper_adapted a := adapted_cut_sub hτ (p.upper_adapted a) (p.upper_continuous a)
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
  zero := .of_forall fun _ _ ↦ by simp only [add_zero, sub_self, and_self]
  net := by
    filter_upwards [p.net] with ω h a t
    change r.push a (τ ω + t) ω - r.push a (τ ω) ω = _
    rw [h a (τ ω + t), h a (τ ω)]
    abel
  physical_range := by
    filter_upwards [p.physical_range] with ω h a t
    exact h a (τ ω + t)
  lower_absent := by
    filter_upwards [p.lower_absent] with ω h a i hi t
    simp only [Pi.sub_apply, h a i hi, sub_self]
  upper_absent := by
    filter_upwards [p.upper_absent] with ω h a i hi t
    simp only [Pi.sub_apply, h a i hi, sub_self]
  lower_support := by
    filter_upwards [p.lower_support] with ω h a i b hi u v huv hp
    refine congrArg (fun x ↦ x - p.lower a (τ ω) ω i)
      (h a i b hi (τ ω + u) (τ ω + v) (add_le_add le_rfl huv) fun q hq ↦ ?_)
    have hh := hp (q - τ ω) (elapsed_Icc hq)
    change b < r.path a (τ ω + (q - τ ω)) ω i at hh
    rwa [add_tsub_cancel_of_le (le_self_add.trans hq.1)] at hh
  upper_support := by
    filter_upwards [p.upper_support] with ω h a i b hi u v huv hp
    refine congrArg (fun x ↦ x - p.upper a (τ ω) ω i)
      (h a i b hi (τ ω + u) (τ ω + v) (add_le_add le_rfl huv) fun q hq ↦ ?_)
    have hh := hp (q - τ ω) (elapsed_Icc hq)
    change r.path a (τ ω + (q - τ ω)) ω i < b at hh
    rwa [add_tsub_cancel_of_le (le_self_add.trans hq.1)] at hh
  trace_zero := by
    filter_upwards [p.trace_zero] with ω h a t i l
    change r.push a (τ ω + t) ω _ - r.push a (τ ω) ω _ = _
    simp only [h, sub_self]

end
end MindFormal.A1553NativeStopping
