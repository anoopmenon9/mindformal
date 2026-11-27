import MindFormal.Run.CountableContinuationRepair.SharpPath

set_option linter.style.header false

/-! Coordinate integration and deterministic D4 barriers on the original
sharp path. The activity reflection and all original innovations remain. -/
namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal

variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

theorem coordinate_interval (G : SharpPath N n V Λ)
    (c : CoordinateIndex (Fin N) n V Λ) (hc : mindFloor c = false)
    {a t lo hi b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hn : |G.driver t.toNNReal c - G.driver a.toNNReal c| ≤ b)
    (hf : ∀ s ∈ Icc a t,
      lo ≤ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c ∧
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c ≤ hi) :
    lo * (t-a) - b ≤ G.state t c - G.state a c ∧
      G.state t c - G.state a c ≤ hi * (t-a) + b := by
  have hd := G.drift_integrable c ha hat
  have hl := intervalIntegral.integral_mono_on hat
    (f := fun _ : ℝ ↦ lo) intervalIntegrable_const hd (fun s hs ↦ (hf s hs).1)
  have hu := intervalIntegral.integral_mono_on hat hd
    (g := fun _ : ℝ ↦ hi) intervalIntegrable_const (fun s hs ↦ (hf s hs).2)
  rw [G.increment c hc ha hat]
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  constructor <;> linarith [(abs_le.mp hn).1,(abs_le.mp hn).2]

theorem trace_interval (G : SharpPath N n V Λ) (i : Fin N) (l : Λ)
    {t lo hi : ℝ} (ht : 0 ≤ t)
    (hstart : lo ≤ mindTrace (G.state 0) i l ∧ mindTrace (G.state 0) i l ≤ hi)
    (hx : ∀ s ∈ Icc 0 t, lo ≤ mindActivity (G.state s) i ∧
      mindActivity (G.state s) i ≤ hi) :
    lo ≤ mindTrace (G.state t) i l ∧ mindTrace (G.state t) i l ≤ hi := by
  have hcont : Continuous fun s ↦ mindTrace (G.state s) i l :=
    (continuous_apply _).comp G.state.continuous
  have hinc (a : ℝ) (ha : a ∈ Icc 0 t) :
      mindTrace (G.state t) i l - mindTrace (G.state a) i l =
        ∫ s in a..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
          (.inr (.inr (.inr (i,l)))) := by
    have h := G.increment (.inr (.inr (.inr (i,l)))) rfl ha.1 ha.2
    have hz (s : ℝ) : G.driver s.toNNReal (.inr (.inr (.inr (i,l)))) = 0 :=
      G.driver_trace _ i l
    rw [hz,hz,sub_self,add_zero] at h
    exact h
  have hu := barrier_upper_le (b := 0) ht
    (fun s ↦ mindTrace (G.state s) i l - hi)
    (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
      (.inr (.inr (.inr (i,l))))) (fun _ ↦ 0) (fun _ ↦ 0)
    (hcont.sub continuous_const).continuousOn
    (G.drift_integrable _ le_rfl ht) intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a ha _ ↦ by have h := hinc a ha; simp only [sub_zero]; linarith)
    (fun s hs hpos ↦ by
      change G.data.rate l * (mindActivity (G.state s) i - mindTrace (G.state s) i l) ≤ 0
      have h := (hx s hs).2
      have hr := G.rate_nonneg l
      nlinarith)
    (sub_nonpos.mpr hstart.2)
  have hl := barrier_upper_le (b := 0) ht
    (fun s ↦ lo - mindTrace (G.state s) i l)
    (fun s ↦ -assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
      (.inr (.inr (.inr (i,l))))) (fun _ ↦ 0) (fun _ ↦ 0)
    (continuous_const.sub hcont).continuousOn
    (G.drift_integrable _ le_rfl ht).neg intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a ha _ ↦ by
      have h := hinc a ha
      rw [intervalIntegral.integral_neg]
      simp only [sub_zero]
      linarith)
    (fun s hs hpos ↦ by
      change -(G.data.rate l * (mindActivity (G.state s) i - mindTrace (G.state s) i l)) ≤ 0
      have h := (hx s hs).1
      have hr := G.rate_nonneg l
      nlinarith)
    (sub_nonpos.mpr hstart.1)
  simp only [intervalIntegral.integral_zero,mul_zero,add_zero] at hl hu
  constructor <;> linarith

end
end MindFormal.A678PracticeCounters
