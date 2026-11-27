import MindFormal.Run.OwnCorridor
import MindFormal.Run.ActualWriting
import MindFormal.Run.ScoreCorridor

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- One coordinate version of the D4 upper barrier. Other contents need
not share this activity cap. The trace has no independent innovation. -/
theorem single_trace_cap (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    {a t X : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hr0 : mindTrace (G.state a) i l ≤ X)
    (hx : ∀ s ∈ Icc a t, mindActivity (G.state s) i ≤ X) :
    mindTrace (G.state t) i l ≤ X := by
  have he := barrier_upper_le (b := 0) hat
    (fun s ↦ mindTrace (G.state s) i l - X)
    (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
      (.inr (.inr (.inr (i, l))))) (fun _ ↦ 0) (fun _ ↦ 0)
    (by unfold mindTrace; fun_prop) (physicalGlobal_drift_coordinate_integrable G _ ha hat)
    intervalIntegrable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun s hs _ ↦ by
      have hh := physicalGlobal_increment G (.inr (.inr (.inr (i, l)))) rfl
        (ha.trans hs.1) hs.2
      change mindTrace (G.state t) i l - mindTrace (G.state s) i l = _ +
        (mindTrace (G.driver t.toNNReal) i l - mindTrace (G.driver s.toNNReal) i l) at hh
      rw [G.driver_trace, G.driver_trace] at hh
      simp only [sub_self, add_zero] at hh
      linarith)
    (fun s hs hp ↦ by
      change G.data.rate l * (mindActivity (G.state s) i - mindTrace (G.state s) i l) ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos (G.rate_nonneg l) (by linarith [hx s hs]))
    (by linarith)
  simpa only [intervalIntegral.integral_zero, zero_add, mul_zero] using
    (sub_le_iff_le_add.mp he)

/-- A face bound for any signed coordinate on the original continuing run.
The allowance bounds the original driver itself, so it pays both endpoints
even when this estimate starts at a later phase. -/
theorem coordinate_upper_face (G : PhysicalGlobalData N n T Λ)
    (c : CoordinateIndex (Fin N) n T Λ) (hc : mindFloor c = false)
    {a t u b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hstart : G.state a c ≤ u)
    (hnoise : ∀ s ∈ Icc a t, |G.driver s.toNNReal c| ≤ b)
    (B : ℝ → ℝ) (hB : IntervalIntegrable B volume a t)
    (hB0 : ∀ s ∈ Icc a t, 0 ≤ B s)
    (hd : ∀ s ∈ Icc a t, u < G.state s c →
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c ≤ B s) :
    G.state t c ≤ u + (∫ s in a..t, B s) + 2 * b := by
  have he := barrier_upper_le hat (fun s ↦ G.state s c - u)
    (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c)
    B (fun s ↦ G.driver s.toNNReal c) (by fun_prop)
    (physicalGlobal_drift_coordinate_integrable G c ha hat) hB hB0 hnoise
    (fun s hs _ ↦ by
      have hh := physicalGlobal_increment G c hc (ha.trans hs.1) hs.2
      linarith)
    (fun s hs hp ↦ hd s hs (by linarith)) (by linarith)
  linarith only [he]

theorem coordinate_lower_face (G : PhysicalGlobalData N n T Λ)
    (c : CoordinateIndex (Fin N) n T Λ) (hc : mindFloor c = false)
    {a t u b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hstart : u ≤ G.state a c)
    (hnoise : ∀ s ∈ Icc a t, |G.driver s.toNNReal c| ≤ b)
    (B : ℝ → ℝ) (hB : IntervalIntegrable B volume a t)
    (hB0 : ∀ s ∈ Icc a t, 0 ≤ B s)
    (hd : ∀ s ∈ Icc a t, G.state s c < u →
      -B s ≤ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c) :
    u - (∫ s in a..t, B s) - 2 * b ≤ G.state t c := by
  have he := barrier_upper_le hat (fun s ↦ u - G.state s c)
    (fun s ↦ -assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c)
    B (fun s ↦ -G.driver s.toNNReal c) (by fun_prop)
    (physicalGlobal_drift_coordinate_integrable G c ha hat).neg hB hB0
    (fun s hs ↦ by simpa only [abs_neg] using hnoise s hs)
    (fun s hs _ ↦ by
      have hh := physicalGlobal_increment G c hc (ha.trans hs.1) hs.2
      rw [intervalIntegral.integral_neg]
      linarith)
    (fun s hs hp ↦ by linarith only [hd s hs (by linarith)]) (by linarith)
  linarith only [he]

end
end MindFormal.A617PaperConsumers
