import MindFormal.Run.SupportRecords
import MindFormal.Tools.NativeTimes

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

def cappedFirstAct (G : PhysicalGlobalData N n T Λ) : ℝ≥0 :=
  (min (G.hitTime false 0) ((1 / 100 : ℝ≥0) : WithTop ℝ≥0)).untopD 0

theorem coe_cappedFirstAct (G : PhysicalGlobalData N n T Λ) :
    (cappedFirstAct G : WithTop ℝ≥0) = min (G.hitTime false 0) (1 / 100 : ℝ≥0) := by
  unfold cappedFirstAct
  generalize G.hitTime false 0 = t
  induction t using WithTop.recTopCoe with
  | top => rw [min_eq_right le_top, WithTop.untopD_coe]
  | coe t => simp only [ ← WithTop.coe_min, WithTop.untopD_coe]

theorem cappedFirstAct_le (G : PhysicalGlobalData N n T Λ) : cappedFirstAct G ≤ 1 / 100 := by
  apply WithTop.coe_le_coe.mp
  rw [coe_cappedFirstAct]
  exact min_le_right _ _

theorem cappedFirstAct_hit (G : PhysicalGlobalData N n T Λ) (B : ℝ≥0)
    {t : ℝ} {i : Fin N} (he : ((G.native B false).search 0).event = some (t, i))
    (ht : t ≤ 1 / 100) : cappedFirstAct G = t.toNNReal := by
  rw [physicalGlobal_native_event, physicalGlobal_event_eq] at he
  have he' := ((censorNativeEvent_some B _ (t, i)).mp he).1
  apply WithTop.coe_injective
  rw [coe_cappedFirstAct, PhysicalGlobalData.hitTime, he']
  change min (t.toNNReal : WithTop ℝ≥0) (1 / 100 : ℝ≥0) = _
  apply min_eq_left
  exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ht)

def releaseBlockClock (G : PhysicalGlobalData N n T Λ) (k : ℕ) : ℝ≥0 :=
  cappedFirstAct G + k * (1 / 5)

theorem releaseBlockClock_succ (G : PhysicalGlobalData N n T Λ) (k : ℕ) :
    releaseBlockClock G (k + 1) = releaseBlockClock G k + 1 / 5 := by
  simp only [releaseBlockClock, Nat.cast_add, Nat.cast_one]
  ring

theorem releaseBlockClock_bound (G : PhysicalGlobalData N n T Λ) (k : ℕ) :
    releaseBlockClock G k ≤ 1 / 100 + k * (1 / 5) := by
  exact add_le_add_left (cappedFirstAct_le G) _

variable {Ω : Type*} [MeasurableSpace Ω] (E : StateExperiment Ω N n T Λ J)

theorem cappedFirstAct_stopping : IsStoppingTime E.ground.filtration
    (fun ω ↦ (cappedFirstAct (E.supportHistory ω) : WithTop ℝ≥0)) := by
  simp only [coe_cappedFirstAct]
  exact ((physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).2.2.2.2
    false 0).min_const (1 / 100)

theorem releaseBlockClock_stopping (k : ℕ) : IsStoppingTime E.ground.filtration
    (fun ω ↦ (releaseBlockClock (E.supportHistory ω) k : WithTop ℝ≥0)) := by
  simpa only [releaseBlockClock, WithTop.coe_add] using
    isStoppingTime_add_const (cappedFirstAct_stopping E) (k * (1 / 5))

theorem stopped_state_measurable (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun ω ↦ (E.supportHistory ω).path (τ ω)) := by
  have hp := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1
  have hprog := hp.stronglyAdapted.isStronglyProgressive_of_continuous
    (fun ω ↦ (E.supportHistory ω).path.continuous)
  exact measurable_stoppedValue hprog hτ

end
end MindFormal.A617PaperConsumers
