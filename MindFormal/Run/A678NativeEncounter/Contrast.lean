import MindFormal.Run.A678NativeEncounter.Sharp
import MindFormal.Run.GivenCompleteHistory.Projection
import MindFormal.Tools.DampedVector

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter.Contrast
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal BigOperators

variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

def W (G : SharpPath N n V Λ) (t : ℝ) (i j : Fin N) := mindRelation (G.state t) i j
def x (G : SharpPath N n V Λ) (t : ℝ) (i : Fin N) := mindActivity (G.state t) i
def gain (G : SharpPath N n V Λ) (t : ℝ) := rowGain G.data (G.input t) (G.state t)
def presence (G : SharpPath N n V Λ) (t : ℝ) (j : Fin N) :=
  G.data.presence (mindTrace (G.state t) j)
def error (G : SharpPath N n V Λ) (t : ℝ) (i : Fin N) :=
  G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i) -
    ∑ k, W G t i k * x G t k
def value (G : SharpPath N n V Λ) (p m j : Fin N) (t : ℝ) := W G t p j - W G t m j
def damping (G : SharpPath N n V Λ) (p m : Fin N) (t : ℝ) :=
  gain G t * (G.data.β * ((x G t p + x G t m) / 2))
def forcing (G : SharpPath N n V Λ) (p m j : Fin N) (t : ℝ) :=
  gain G t * ((1 - G.data.β) * presence G t j * (error G t p - error G t m) +
    G.data.β * (x G t p - x G t m) * (presence G t j - (W G t p j + W G t m j) / 2))

theorem drift (G : SharpPath N n V Λ) (p m j : Fin N) (t : ℝ) :
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (p, j)) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (m, j)) =
      forcing G p m j t - damping G p m t * value G p m j t := by
  simp only [assembledDrift, Sum.elim_inl, forcing, damping, value, gain, rowGain,
    presence, error, W, x]
  ring

theorem damping_integrable (G : SharpPath N n V Λ)
    (hr : PhysicalCoefficientRegularity G.data) (hu : Measurable G.input)
    (p m : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable (damping G p m) volume 0 H :=
  gain_path_integrable G.data hr hH G.input hu (fun t _ ↦ G.input_nonneg t)
    G.state G.state.continuous (fun t _ j ↦ (G.physical t).2 j)
    _ (by unfold x mindActivity; fun_prop)

theorem forcing_integrable (G : SharpPath N n V Λ)
    (hr : PhysicalCoefficientRegularity G.data) (hu : Measurable G.input)
    (p m j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable (forcing G p m j) volume 0 H := by
  have hd := (G.drift_integrable (.inl (p, j)) le_rfl hH).sub
    (G.drift_integrable (.inl (m, j)) le_rfl hH)
  have hm := (damping_integrable G hr hu p m hH).mul_continuousOn
    (show Continuous (value G p m j) by unfold value W mindRelation; fun_prop).continuousOn
  apply (hd.add hm).congr
  intro t _
  dsimp only
  rw [drift]
  ring

/-- The innovation is an actual covering original row, identified on the
whole horizon. No terminal-dependent stochastic integrand is introduced. -/
theorem kernel (G : SharpPath N n V Λ)
    (hr : PhysicalCoefficientRegularity G.data) (hu : Measurable G.input)
    (p m j : Fin N) {H : ℝ} (hH : 0 ≤ H) (ξ : ℝ → ℝ) (hξ : Continuous ξ)
    (hid : ∀ t ∈ Icc 0 H, ξ t =
      G.driver t.toNNReal (.inl (p, j)) - G.driver t.toNNReal (.inl (m, j))) :
    value G p m j H = doseRetention (damping G p m) H * value G p m j 0 +
      (∫ t in (0 : ℝ)..H, doseKernel (damping G p m) H t * forcing G p m j t) +
      (ξ H - ∫ t in (0 : ℝ)..H, doseKernel (damping G p m) H t * damping G p m t * ξ t) := by
  apply linear_variation_kernel hH _ _ _ _ (damping_integrable G hr hu p m hH)
    (forcing_integrable G hr hu p m j hH)
    (by unfold value W mindRelation; fun_prop) hξ
  intro t ht
  have hp := G.increment (.inl (p, j)) rfl le_rfl ht.1
  have hm := G.increment (.inl (m, j)) rfl le_rfl ht.1
  have hi := intervalIntegral.integral_sub
    (G.drift_integrable (.inl (p, j)) le_rfl ht.1)
    (G.drift_integrable (.inl (m, j)) le_rfl ht.1)
  simp_rw [drift] at hi
  rw [hid t ht]
  simp only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] at hp hm
  change _ = _ + (∫ u in (0 : ℝ)..t, _) + _
  dsimp only [value, W, mindRelation] at hi ⊢
  linarith

theorem acquisition (G : SharpPath N n V Λ)
    (hr : PhysicalCoefficientRegularity G.data) (hu : Measurable G.input)
    (p m j : Fin N) {H star allowance : ℝ} (hH : 0 ≤ H)
    (ξ : ℝ → ℝ) (hξ : Continuous ξ)
    (hid : ∀ t ∈ Icc 0 H, ξ t =
      G.driver t.toNNReal (.inl (p, j)) - G.driver t.toNNReal (.inl (m, j)))
    (hpos : ∀ t ∈ Icc 0 H, 0 ≤ damping G p m t)
    (excitation : ∀ t ∈ Icc 0 H, damping G p m t * star ≤ forcing G p m j t)
    (noise : ∀ t ∈ Icc 0 H, |ξ t| ≤ allowance) :
    doseRetention (damping G p m) H * value G p m j 0 +
      star * (1 - doseRetention (damping G p m) H) - 2 * allowance ≤ value G p m j H := by
  have hμ := damping_integrable G hr hu p m hH
  have hf := forcing_integrable G hr hu p m j hH
  have hforce : star * (1 - doseRetention (damping G p m) H) ≤
      ∫ t in (0 : ℝ)..H, doseKernel (damping G p m) H t * forcing G p m j t := by
    have h := intervalIntegral.integral_mono_on hH
      ((doseKernel_loss_integrable hμ).mul_const star)
      (hf.continuousOn_mul (doseKernel_continuousOn hμ)) (fun t ht ↦ by
        have he := mul_le_mul_of_nonneg_left (excitation t ht)
          (doseKernel_pos (damping G p m) H t).le
        simpa only [mul_assoc] using he)
    rw [intervalIntegral.integral_mul_const, doseKernel_loss_mass hμ] at h
    nlinarith
  have hn := damped_noise_bound hH hμ hpos hξ.continuousOn
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using noise t ht)
  simp only [smul_eq_mul, Real.norm_eq_abs] at hn
  have hb : 0 ≤ allowance := (abs_nonneg _).trans (noise 0 ⟨le_rfl, hH⟩)
  have hr0 : 0 < doseRetention (damping G p m) H := Real.exp_pos _
  rw [kernel G hr hu p m j hH ξ hξ hid]
  nlinarith [(abs_le.mp hn).1, mul_nonneg hr0.le hb]

theorem sufficient_dose {A star margin allowance : ℝ}
    (hstar : 0 < star) (feasible : margin + 2 * allowance < star)
    (dose : Real.log (star / (star - margin - 2 * allowance)) ≤ A) :
    margin ≤ star * (1 - Real.exp (-A)) - 2 * allowance := by
  have hg : 0 < star - margin - 2 * allowance := by linarith
  have he := Real.exp_le_exp.mpr dose
  rw [Real.exp_log (div_pos hstar hg)] at he
  have hprod : Real.exp (-A) * Real.exp A = 1 := by rw [← Real.exp_add]; simp
  have hm := mul_le_mul_of_nonneg_left he (Real.exp_pos (-A)).le
  rw [hprod] at hm
  have hh := (div_le_iff₀ hg).mp (show
      star * Real.exp (-A) / (star - margin - 2 * allowance) ≤ 1 by convert hm using 1; ring)
  nlinarith

end
end MindFormal.A678NativeEncounter.Contrast
