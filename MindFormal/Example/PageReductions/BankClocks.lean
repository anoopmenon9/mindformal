import MindFormal.Example.PageReductions.Bank
import MindFormal.Run.SupportRecords
import MindFormal.Tools.NativeTimes
set_option linter.style.header false

/-! Bounded clocks derived from the bank's actual first native action. -/
namespace MindFormal.PageReductions.Bank.InWorld
noncomputable section
open PageBank hiding parameters experiment experimentWorld
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (Flat.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
  (W : ConstructedWorld (Flat.mind (parameters s hs)) G)

local notation "bank" => experimentWorld P s hs G hG H W

/-- First native action, capped at the header deadline only when necessary. -/
def headerClock (ω : Ω) : ℝ≥0 :=
  (min (((bank).supportHistory ω).hitTime false 0) ((1 / 100 : ℝ≥0) : WithTop ℝ≥0)).untopD 0

theorem coe_headerClock (ω : Ω) :
    ((headerClock P s hs G hG H W ω : ℝ≥0) : WithTop ℝ≥0) =
      min (((bank).supportHistory ω).hitTime false 0) (1 / 100 : ℝ≥0) := by
  unfold headerClock
  generalize ((bank).supportHistory ω).hitTime false 0 = t
  induction t using WithTop.recTopCoe with
  | top => rw [min_eq_right le_top, WithTop.untopD_coe]
  | coe t => simp only [← WithTop.coe_min, WithTop.untopD_coe]

/-- The header clock is a stopping time by the original run's native-clock
theorem. Neither a clock nor its stopping property is supplied as a premise. -/
theorem headerClock_stopping : IsStoppingTime G.filtration
    (fun ω ↦ ((headerClock P s hs G hG H W ω : ℝ≥0) : WithTop ℝ≥0)) := by
  simp only [coe_headerClock]
  exact ((physicalBrownian_adapted_stopping (bank).own.data.toPhysicalNoiseData).2.2.2.2
    false 0).min_const (1 / 100)

theorem headerClock_le (ω : Ω) : headerClock P s hs G hG H W ω ≤ 1 / 100 := by
  apply WithTop.coe_le_coe.mp
  rw [coe_headerClock]
  exact min_le_right _ _

/-- An actual first hit by .01 is the capped header clock itself. -/
theorem headerClock_hit (B : ℝ≥0) (ω : Ω) {t : ℝ} {i : Fin 3}
    (he : ((((bank).supportHistory ω).native B false).search 0).event = some (t, i))
    (ht : t ≤ 1 / 100) : headerClock P s hs G hG H W ω = t.toNNReal := by
  rw [physicalGlobal_native_event, physicalGlobal_event_eq] at he
  have he' := ((censorNativeEvent_some B _ (t, i)).mp he).1
  apply WithTop.coe_injective
  rw [coe_headerClock, PhysicalGlobalData.hitTime, he']
  change min (t.toNNReal : WithTop ℝ≥0) (1 / 100 : ℝ≥0) = _
  apply min_eq_left
  exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr (by exact ht))

/-- Gate starts are .2 apart from the random first native action. -/
def blockClock (k : ℕ) (ω : Ω) : ℝ≥0 := headerClock P s hs G hG H W ω + k * (1 / 5)

theorem blockClock_stopping (k : ℕ) : IsStoppingTime G.filtration
    (fun ω ↦ ((blockClock P s hs G hG H W k ω : ℝ≥0) : WithTop ℝ≥0)) := by
  simpa only [blockClock, WithTop.coe_add] using
    isStoppingTime_add_const (headerClock_stopping P s hs G hG H W) (k * (1 / 5))

theorem blockClock_succ (k : ℕ) (ω : Ω) :
    blockClock P s hs G hG H W (k + 1) ω = blockClock P s hs G hG H W k ω + 1 / 5 := by
  simp only [blockClock, Nat.cast_add, Nat.cast_one]
  ring

theorem blockClock_bound (k : ℕ) (ω : Ω) :
    blockClock P s hs G hG H W k ω ≤ 1 / 100 + k * (1 / 5) := by
  change headerClock P s hs G hG H W ω + k * (1 / 5) ≤ _
  gcongr
  exact headerClock_le P s hs G hG H W ω

/-- The original continuous adapted state is measurable at any stopping clock. -/
theorem stopped_state_measurable (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun ω ↦ ((bank).supportHistory ω).path (τ ω)) := by
  have hp := (physicalBrownian_adapted_stopping (bank).own.data.toPhysicalNoiseData).1
  have hprog := hp.stronglyAdapted.isStronglyProgressive_of_continuous
    (fun ω ↦ ((bank).supportHistory ω).path.continuous)
  exact measurable_stoppedValue hprog (hτ)


/-- The full physical state at the header clock is known at that clock.
This uses the original run's adaptation and continuity, without conditioning
on innovations after its first native act. -/
theorem header_state_measurable :
    Measurable[(headerClock_stopping P s hs G hG H W).measurableSpace]
      (fun ω ↦ ((bank).supportHistory ω).path (headerClock P s hs G hG H W ω)) :=
  stopped_state_measurable P s hs G hG H W _ (headerClock_stopping P s hs G hG H W)

/-- State at a gate release is known at that release. -/
theorem block_state_measurable (k : ℕ) :
    Measurable[(blockClock_stopping P s hs G hG H W k).measurableSpace]
      (fun ω ↦ ((bank).supportHistory ω).path (blockClock P s hs G hG H W k ω)) :=
  stopped_state_measurable P s hs G hG H W _ (blockClock_stopping P s hs G hG H W k)

end
end MindFormal.PageReductions.Bank.InWorld

namespace MindFormal.PageReductions.Bank
noncomputable section
open PageBank (Program)
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (Flat.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)

/-- The delivered exact-world instance of `InWorld.headerClock`. -/
abbrev headerClock := @InWorld.headerClock Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

/-- The delivered exact-world instance of `InWorld.coe_headerClock`. -/
abbrev coe_headerClock := @InWorld.coe_headerClock Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

/-- The delivered exact-world instance of `InWorld.headerClock_stopping`. -/
abbrev headerClock_stopping := @InWorld.headerClock_stopping Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

/-- The delivered exact-world instance of `InWorld.headerClock_le`. -/
abbrev headerClock_le := @InWorld.headerClock_le Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

/-- The delivered exact-world instance of `InWorld.headerClock_hit`. -/
abbrev headerClock_hit := @InWorld.headerClock_hit Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

/-- The delivered exact-world instance of `InWorld.blockClock`. -/
abbrev blockClock := @InWorld.blockClock Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

/-- The delivered exact-world instance of `InWorld.blockClock_stopping`. -/
abbrev blockClock_stopping := @InWorld.blockClock_stopping Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

/-- The delivered exact-world instance of `InWorld.blockClock_succ`. -/
abbrev blockClock_succ := @InWorld.blockClock_succ Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

/-- The delivered exact-world instance of `InWorld.blockClock_bound`. -/
abbrev blockClock_bound := @InWorld.blockClock_bound Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

/-- The delivered exact-world instance of `InWorld.header_state_measurable`. -/
abbrev header_state_measurable := @InWorld.header_state_measurable Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

end
end MindFormal.PageReductions.Bank
