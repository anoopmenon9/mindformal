import MindFormal.Run.CountableContinuationRepair.SharpPath
import MindFormal.Tools.A595Carried.ConvolutionRestart

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29 part 6 tools: the band bound of the exponential convolution, continuous
induction on a closed interval, and per-content trace barriers on a sharp path. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal

/-- A target between `lo` and `hi` inside `(0,s)` keeps the convolution between the
two exponential mixtures of its start with `lo` and `hi`. -/
theorem expConv_band {ν x₀ s lo hi : ℝ} {T : ℝ → ℝ} (hν : 0 < ν) (hs : 0 ≤ s)
    (hT : IntervalIntegrable T volume 0 s) (hlo : ∀ w ∈ Ioo 0 s, lo ≤ T w)
    (hhi : ∀ w ∈ Ioo 0 s, T w ≤ hi) :
    Real.exp (-ν * s) * x₀ + (1 - Real.exp (-ν * s)) * lo ≤ expConv ν x₀ T s ∧
      expConv ν x₀ T s ≤ Real.exp (-ν * s) * x₀ + (1 - Real.exp (-ν * s)) * hi := by
  have hk := expKernel_integral hν s
  have hcont : Continuous fun w ↦ Real.exp (-ν * (s - w)) := by fun_prop
  have hTi : IntervalIntegrable (fun w ↦ Real.exp (-ν * (s - w)) * T w) volume 0 s :=
    hT.continuousOn_mul hcont.continuousOn
  have hc (c : ℝ) : ν * ∫ w in (0:ℝ)..s, Real.exp (-ν * (s - w)) * c =
      (1 - Real.exp (-ν * s)) * c := by
    rw [intervalIntegral.integral_mul_const, ← mul_assoc, hk]
  have hci (c : ℝ) : IntervalIntegrable (fun w ↦ Real.exp (-ν * (s - w)) * c) volume 0 s :=
    (hcont.mul continuous_const).intervalIntegrable _ _
  have h1 : ∫ w in (0:ℝ)..s, Real.exp (-ν * (s - w)) * lo ≤
      ∫ w in (0:ℝ)..s, Real.exp (-ν * (s - w)) * T w :=
    intervalIntegral.integral_mono_on_of_le_Ioo hs (hci lo) hTi fun w hw ↦
      mul_le_mul_of_nonneg_left (hlo w hw) (Real.exp_pos _).le
  have h2 : ∫ w in (0:ℝ)..s, Real.exp (-ν * (s - w)) * T w ≤
      ∫ w in (0:ℝ)..s, Real.exp (-ν * (s - w)) * hi :=
    intervalIntegral.integral_mono_on_of_le_Ioo hs hTi (hci hi) fun w hw ↦
      mul_le_mul_of_nonneg_left (hhi w hw) (Real.exp_pos _).le
  rw [expConv_eq]
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hν.le
    rw [hc] at this; linarith
  · have := mul_le_mul_of_nonneg_left h2 hν.le
    rw [hc] at this; linarith

/-- Continuous induction: when the failure set of `Q` is closed and `Q` at each time
of `[a,b]` follows from `Q` on the half-open interval before it, `Q` holds on `[a,b]`. -/
theorem bootstrap_Icc {a b : ℝ} (Q : ℝ → Prop) (hc : IsClosed {s | ¬ Q s})
    (hstep : ∀ σ ∈ Icc a b, (∀ s ∈ Ico a σ, Q s) → Q σ) : ∀ s ∈ Icc a b, Q s := by
  by_contra hne
  push Not at hne
  obtain ⟨t0, ht0, hq0⟩ := hne
  have hBc : IsClosed (Icc a b ∩ {s | ¬ Q s}) := isClosed_Icc.inter hc
  have hne : (Icc a b ∩ {s | ¬ Q s}).Nonempty := ⟨t0, ht0, hq0⟩
  have hbdd : BddBelow (Icc a b ∩ {s | ¬ Q s}) := ⟨a, fun s hs ↦ hs.1.1⟩
  have hσ := hBc.csInf_mem hne hbdd
  apply hσ.2
  apply hstep _ hσ.1
  intro s hs
  by_contra hq
  have : sInf (Icc a b ∩ {s | ¬ Q s}) ≤ s := csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans hσ.1.2⟩, hq⟩
  linarith [hs.2]

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- D4's trace of one content stays at most `X` while its own activity does, from a
start at most `X`; traces carry no innovation. -/
theorem trace_upper_of (G : SharpPath N n T Λ) {a t X : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (i : Fin N) (l : Λ) (hr0 : mindTrace (G.state a) i l ≤ X)
    (hx : ∀ s ∈ Icc a t, mindActivity (G.state s) i ≤ X) :
    mindTrace (G.state t) i l ≤ X := by
  have hw := barrier_upper_le (b := 0) ht (fun s ↦ mindTrace (G.state s) i l - X)
    (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inr (i, l)))))
    (fun _ ↦ 0) (fun _ ↦ 0)
    (((continuous_apply _).comp G.state.continuous).sub continuous_const).continuousOn
    (G.drift_integrable _ ha ht) intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a' ha' _ ↦ by
      have hinc := G.increment (.inr (.inr (.inr (i, l)))) rfl (ha.trans ha'.1) ha'.2
      have hd0 (u : ℝ) : G.driver u.toNNReal (.inr (.inr (.inr (i, l)))) = 0 :=
        G.driver_trace u.toNNReal i l
      rw [hd0, hd0] at hinc
      change mindTrace (G.state t) i l - mindTrace (G.state a') i l = _ at hinc
      simp only [sub_zero, add_zero] at hinc ⊢
      linarith)
    (fun s hs hpos ↦ by
      simp only [assembledDrift, Sum.elim_inr]
      have := hx s hs
      have hr := G.rate_nonneg l
      change 0 < mindTrace (G.state s) i l - X at hpos
      nlinarith)
    (sub_nonpos.mpr hr0)
  simp only [intervalIntegral.integral_zero, mul_zero, add_zero] at hw
  linarith

/-- D4's trace of one content stays at least `X` while its own activity does, from a
start at least `X`. -/
theorem trace_lower_of (G : SharpPath N n T Λ) {a t X : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (i : Fin N) (l : Λ) (hr0 : X ≤ mindTrace (G.state a) i l)
    (hx : ∀ s ∈ Icc a t, X ≤ mindActivity (G.state s) i) :
    X ≤ mindTrace (G.state t) i l := by
  have hw := barrier_upper_le (b := 0) ht (fun s ↦ X - mindTrace (G.state s) i l)
    (fun s ↦ -assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inr (i, l)))))
    (fun _ ↦ 0) (fun _ ↦ 0)
    (continuous_const.sub ((continuous_apply _).comp G.state.continuous)).continuousOn
    (G.drift_integrable _ ha ht).neg intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a' ha' _ ↦ by
      have hinc := G.increment (.inr (.inr (.inr (i, l)))) rfl (ha.trans ha'.1) ha'.2
      have hd0 (u : ℝ) : G.driver u.toNNReal (.inr (.inr (.inr (i, l)))) = 0 :=
        G.driver_trace u.toNNReal i l
      rw [hd0, hd0] at hinc
      change mindTrace (G.state t) i l - mindTrace (G.state a') i l = _ at hinc
      simp only [sub_zero, add_zero, intervalIntegral.integral_neg] at hinc ⊢
      linarith)
    (fun s hs hpos ↦ by
      simp only [assembledDrift, Sum.elim_inr]
      have := hx s hs
      have hr := G.rate_nonneg l
      change 0 < X - mindTrace (G.state s) i l at hpos
      change -(G.data.rate l * (mindActivity (G.state s) i - mindTrace (G.state s) i l)) ≤ 0
      nlinarith)
    (sub_nonpos.mpr hr0)
  simp only [intervalIntegral.integral_zero, mul_zero, add_zero] at hw
  linarith

end
end MindFormal.A705SharedDescriptions
