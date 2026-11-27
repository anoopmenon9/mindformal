import MindFormal.Example.A617PaperConsumers.FormationFilters

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The other side of the exact D4 phase comparison. -/
theorem trace_upper_from {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (P : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    {a t c : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hl : 0 < P.data.rate l)
    (hx : ∀ s ∈ Icc a t, mindActivity (P.state s) i ≤ c) :
    mindTrace (P.state t) i l ≤
      c + (mindTrace (P.state a) i l - c) * Real.exp (-P.data.rate l * (t - a)) := by
  let f : ℝ → ℝ := fun s ↦ mindActivity (P.state s) i
  have hc : Continuous f := by unfold f mindActivity; fun_prop
  have he s (hs : 0 ≤ s) : mindTrace (P.state s) i l =
      expConv (P.data.rate l) (mindTrace (P.state 0) i l) f s := by
    rw [A595Carried.actual_trace_convolution P i l hs, expConv_eq]
  have hh := ChoicePreparations.Cycle.convolution_restart
    (ν := P.data.rate l) (x0 := mindTrace (P.state 0) i l) ha hat (hc.intervalIntegrable 0 t)
  rw [ ← he t (ha.trans hat), ← he a ha] at hh
  have hI := intervalIntegral.integral_mono_on (μ := volume) hat
    ((by fun_prop : Continuous fun s ↦ Real.exp (-P.data.rate l * (t - s)) * f
        s).intervalIntegrable a t)
    ((by fun_prop : Continuous fun s ↦ Real.exp (-P.data.rate l * (t - s)) * c).intervalIntegrable
        a t)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hx s hs) (Real.exp_pos _).le)
  rw [intervalIntegral.integral_mul_const] at hI
  have hJ := mul_le_mul_of_nonneg_left hI hl.le
  have hk := ChoicePreparations.Cycle.kernel_window (a := a) (t := t) hl.ne'
  rw [ ← mul_assoc, hk] at hJ
  nlinarith only [hh, hJ]

/-- A later phase pays both endpoints of the original activity driver. -/
theorem activity_original_band {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (P : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t lo hi b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hlh : lo ≤ hi) (hb : 0 ≤ b)
    (hT : ∀ s ∈ Ioc a t, lo ≤ P.target i s ∧ P.target i s ≤ hi)
    (hξ : ∀ s ∈ Icc a t, |P.driver s.toNNReal (.inr (.inl i))| ≤ b) :
    referenceActivity P.data.activity.ν lo (mindActivity (P.state a) i) (t - a) - 4 * b ≤
        mindActivity (P.state t) i ∧
      mindActivity (P.state t) i ≤
        referenceActivity P.data.activity.ν hi (mindActivity (P.state a) i) (t - a) + 4 * b := by
  have hh := P.activity_from_bounds i ha hat hlo hhi hlh (b := 2 * b) (by positivity) hT
    (by
      intro s hs
      have h1 := hξ s hs
      have h2 := hξ a ⟨le_rfl, hat⟩
      exact (abs_sub _ _).trans (by linarith only [h1, h2]))
  constructor <;> linarith only [hh.1, hh.2]

end
end MindFormal.A617PaperConsumers.Formation
