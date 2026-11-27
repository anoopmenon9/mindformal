import MindFormal.Tools.A699Shared.ReflectedBrownianPath
import MindFormal.Tools.A699Shared.StoppedUnitRow
import MindFormal.Tools.A699Shared.StoppedLevelRange
import MindFormal.Tools.A699Shared.StoppedFloor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 mΩ}

def reflectedProcess (z : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun s ↦ W s ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  reflectedBrownianPath z (fun s ↦ W s ω) (hc ω) t

def reflectedStopTime (z l : ℝ) (H : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun s ↦ W s ω) : Ω → ℝ≥0 :=
  cappedLevelHit (reflectedProcess z W hc) l H

def reflectedStopped (z l : ℝ) (H : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun s ↦ W s ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  reflectedProcess z W hc (min t (reflectedStopTime z l H W hc ω)) ω

def reflectedStoppedPush (z l : ℝ) (H : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun s ↦ W s ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  reflectedBrownianPush z (fun s ↦ W s ω) (hc ω)
    (min t (reflectedStopTime z l H W hc ω))

variable {z l : ℝ} (hz : 0 ≤ z) (hzl : z ≤ l) (H : ℝ≥0)
  (W : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun s ↦ W s ω)

include hz

omit mΩ in
theorem reflectedStopped_continuous (ω : Ω) :
    Continuous fun t ↦ reflectedStopped z l H W hc t ω :=
  (reflectedBrownianPath_continuous hz _ (hc ω)).comp (continuous_id.min continuous_const)

omit mΩ in
theorem reflectedStoppedPush_continuous (ω : Ω) :
    Continuous fun t ↦ reflectedStoppedPush z l H W hc t ω :=
  (reflectedBrownianPush_continuous hz _ (hc ω)).comp (continuous_id.min continuous_const)

include hzl in
omit mΩ in
theorem reflectedStopped_range (t : ℝ≥0) (ω : Ω) :
    reflectedStopped z l H W hc t ω ∈ Icc 0 l := by
  refine ⟨reflectedBrownianPath_nonneg hz _ (hc ω) _, ?_⟩
  change reflectedProcess z W hc (min t (reflectedStopTime z l H W hc ω)) ω ≤ l
  exact cappedLevelHit_before_le (X := reflectedProcess z W hc)
    (reflectedBrownianPath_continuous hz _ (hc ω))
    ((reflectedBrownianPath_zero hz _ (hc ω)).trans_le hzl) (min_le_right _ _)

omit mΩ in
theorem reflectedStopped_zero (ω : Ω) : reflectedStopped z l H W hc 0 ω = z := by
  simpa only [reflectedStopped, reflectedProcess, min_eq_left (show (0 : ℝ≥0) ≤
    reflectedStopTime z l H W hc ω from bot_le)] using reflectedBrownianPath_zero hz _ (hc ω)

omit mΩ in
theorem reflectedStoppedPush_zero (ω : Ω) : reflectedStoppedPush z l H W hc 0 ω = 0 := by
  simpa only [reflectedStoppedPush, min_eq_left (show (0 : ℝ≥0) ≤
    reflectedStopTime z l H W hc ω from bot_le)] using reflectedBrownianPush_zero hz _ (hc ω)

omit mΩ in
theorem reflectedStoppedPush_floor (ω : Ω) :
    MonotoneOn (fun t ↦ reflectedStoppedPush z l H W hc t ω) (Icc 0 H) ∧
    ∀ a b : ℝ≥0, a ≤ b → b ≤ H →
      (∀ t ∈ Icc a b, 0 < reflectedStopped z l H W hc t ω) →
        reflectedStoppedPush z l H W hc a ω = reflectedStoppedPush z l H W hc b ω :=
  floor_push_stopped (cappedLevelHit_le _ l H ω) _ _
    (reflectedBrownianPush_local hz _ (hc ω) H).1
    (reflectedBrownianPush_local hz _ (hc ω) H).2

theorem reflectedStopTime_stopping (ha : StronglyAdapted ℱ W) :
    IsStoppingTime ℱ (fun ω ↦ (reflectedStopTime z l H W hc ω : WithTop ℝ≥0)) :=
  isStoppingTime_cappedLevelHit (reflectedBrownianPath_adapted ℱ z W hc ha)
    (fun ω ↦ reflectedBrownianPath_continuous hz _ (hc ω)) l H

theorem reflectedStopped_adapted (ha : StronglyAdapted ℱ W) :
    StronglyAdapted ℱ (reflectedStopped z l H W hc) := by
  have he : reflectedStopped z l H W hc = stoppedProcess (reflectedProcess z W hc)
      (fun ω ↦ (reflectedStopTime z l H W hc ω : WithTop ℝ≥0)) := by
    funext t ω
    simp only [reflectedStopped, stoppedProcess, ← WithTop.coe_min]
    rfl
  rw [he]
  exact (reflectedBrownianPath_adapted ℱ z W hc ha).stoppedProcess
    (fun ω ↦ reflectedBrownianPath_continuous hz _ (hc ω))
    (reflectedStopTime_stopping hz H W hc ha)

theorem reflectedStoppedPush_adapted (ha : StronglyAdapted ℱ W) :
    StronglyAdapted ℱ (reflectedStoppedPush z l H W hc) := by
  have he : reflectedStoppedPush z l H W hc = stoppedProcess
      (fun t ω ↦ reflectedBrownianPush z (fun s ↦ W s ω) (hc ω) t)
      (fun ω ↦ (reflectedStopTime z l H W hc ω : WithTop ℝ≥0)) := by
    funext t ω
    simp only [reflectedStoppedPush, stoppedProcess, ← WithTop.coe_min]
    rfl
  rw [he]
  exact (reflectedBrownianPush_adapted ℱ z W hc ha).stoppedProcess
    (fun ω ↦ reflectedBrownianPush_continuous hz _ (hc ω))
    (reflectedStopTime_stopping hz H W hc ha)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Unit → ℝ≥0 → Ω → ℝ}

/-- The constructed reflected path, stopped at its actual first level hit,
is its original stopped unit Brownian integral plus its physical floor
push. The same stop is used in the coefficient and the path. -/
theorem reflectedStopped_original (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun s ↦ B () s ω) :
    ∀ᵐ ω ∂μ, ∀ t, reflectedStopped z l H (B ()) hc t ω = z +
      reflectedStoppedPush z l H (B ()) hc t ω +
        rowCont hB H (stoppedUnitRow H
          (reflectedStopTime_stopping (l := l) hz H (B ()) hc (hB.adapted ()))) t ω := by
  have hi := stoppedUnitRow_integral hB H
    (reflectedStopTime_stopping (l := l) hz H (B ()) hc (hB.adapted ()))
    (fun ω ↦ cappedLevelHit_le _ l H ω)
  filter_upwards [hi] with ω hi t
  rw [hi t]
  dsimp only [reflectedStopped, reflectedStoppedPush, reflectedBrownianPush, reflectedProcess]
  ring

end
end MindFormal.A699Shared
