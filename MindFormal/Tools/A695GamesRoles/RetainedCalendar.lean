import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles.RetainedCalendar
noncomputable section
open Set MeasureTheory

def duration (rate : ℝ) : ℝ := Real.log 2/rate
def period (rate : ℝ) : ℝ := 8+duration rate
def freeTime (rate : ℝ) (j : ℕ) : ℝ := (j:ℝ)*period rate
def horizon (rate : ℝ) : ℝ := freeTime rate 3+2

theorem duration_positive {rate : ℝ} (hr : 0 < rate) : 0 < duration rate :=
  div_pos (Real.log_pos (by norm_num)) hr

theorem period_gt {rate : ℝ} (hr : 0 < rate) : 8 < period rate := by
  have hp := duration_positive hr
  dsimp [period]
  linarith

theorem horizon_positive {rate : ℝ} (hr : 0 < rate) : 0 < horizon rate := by
  have hp := period_gt hr
  norm_num [horizon,freeTime]
  linarith

theorem freeTime_step (rate : ℝ) (j : ℕ) :
    freeTime rate (j+1)=freeTime rate j+period rate := by
  simp only [freeTime,Nat.cast_add,Nat.cast_one]
  ring

theorem freeTime_separated {rate : ℝ} (hr : 0 < rate) {j k : ℕ} (hjk : j < k) :
    freeTime rate j+8 < freeTime rate k := by
  have hk : (j:ℝ)+1 ≤ k := by exact_mod_cast hjk
  have hp := period_gt hr
  have hm := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ period rate)
  dsimp [freeTime]
  nlinarith

def offered (rate width : ℝ) (j : ℕ) (offset : ℝ) : Set ℝ :=
  Icc (freeTime rate j+offset) (freeTime rate j+offset+width)

def freeReceipt (rate width : ℝ) (j : ℕ) : Set ℝ :=
  Ioc (freeTime rate j+2*width) (freeTime rate j+2*width+1)

def trainingReceipt (rate : ℝ) (j : ℕ) : Set ℝ :=
  Ioc (freeTime rate j+6) (freeTime rate j+6+duration rate)

theorem training_before_next (rate : ℝ) (j : ℕ) :
    freeTime rate j+6+duration rate+2=freeTime rate (j+1) := by
  rw [freeTime_step]
  dsimp [period]
  ring

theorem offered_measurable (rate width : ℝ) (j : ℕ) (offset : ℝ) :
    MeasurableSet (offered rate width j offset) := measurableSet_Icc

theorem freeReceipt_measurable (rate width : ℝ) (j : ℕ) :
    MeasurableSet (freeReceipt rate width j) := measurableSet_Ioc

theorem trainingReceipt_measurable (rate : ℝ) (j : ℕ) :
    MeasurableSet (trainingReceipt rate j) := measurableSet_Ioc

end
end MindFormal.A695GamesRoles.RetainedCalendar
