import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.World
import MindFormal.Tools.RetellingSeparation.WindowBill
set_option linter.style.header false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory

/-- A deterministic envelope for all possible prompt durations, including
unsuccessful responses. Verified answers can only shorten these windows. -/
def calendarPulse (t : ℝ) : ℝ :=
  closedWindow delay (100+questionLength) t+
    closedWindow (200-questionLength) (200+questionLength) t+
    closedWindow (300-questionLength) (300+questionLength) t

theorem calendarPulse_nonnegative (t : ℝ) : 0 ≤ calendarPulse t :=
  add_nonneg (add_nonneg (closedWindow_nonnegative _ _ _) (closedWindow_nonnegative _ _ _))
    (closedWindow_nonnegative _ _ _)

theorem calendarPulse_integrable (a b : ℝ) :
    IntervalIntegrable calendarPulse volume a b :=
  ((closedWindow_interval _ _ _ _).add (closedWindow_interval _ _ _ _)).add
    (closedWindow_interval _ _ _ _)

theorem calendarPulse_bill {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t,calendarPulse u) ≤ 600*epsilon := by
  have hq : 0 ≤ questionLength := by norm_num [questionLength,epsilon]
  have h1 := closedWindow_bill (a := delay) (b := 100+questionLength)
    (by unfold delay; linarith) ht
  have h2 := closedWindow_bill (a := 200-questionLength) (b := 200+questionLength)
    (by linarith) ht
  have h3 := closedWindow_bill (a := 300-questionLength) (b := 300+questionLength)
    (by linarith) ht
  unfold calendarPulse
  rw [intervalIntegral.integral_add ((closedWindow_interval _ _ _ _).add
    (closedWindow_interval _ _ _ _)) (closedWindow_interval _ _ _ _),
    intervalIntegral.integral_add (closedWindow_interval _ _ _ _) (closedWindow_interval _ _ _ _)]
  unfold delay questionLength at *
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
