import MindFormal.Example.A617Judgment.EpisodeQueryNative
import MindFormal.Example.A617Judgment.EpisodeCalendarComparison
import MindFormal.Tools.A617Judgment.EpisodeCalendarConvolution
set_option linter.style.header false

/-! PN3's first two Volterra iterates for a replacement calendar. All
matrix entries and all pool members remain in each evaluation. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
variable {N : ℕ}

def pulseField (σ g : ℝ) (G : Fin N → Fin N → ℝ) (a b : Fin N) (H t : ℝ)
    (x : Fin N → ℝ) : Fin N → ℝ :=
  if t ≤ H then field σ g G a x else field σ g G b x

theorem pulseField_integrable {σ g M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) (a b : Fin N) (H : ℝ) (x : C(ℝ, Fin N → ℝ))
    (i : Fin N) (v w : ℝ) :
    IntervalIntegrable (fun t ↦ pulseField σ g G a b H t (x t) i) volume v w := by
  have hc (e : Fin N) : Continuous fun t ↦ field σ g G e (x t) i :=
    (continuous_apply i).comp ((contract hσ hM g G e hrow hL).2.continuous.comp x.continuous)
  simpa only [pulseField,ite_apply] using
    intervalIntegrable_time_ite ((hc a).intervalIntegrable v w) ((hc b).intervalIntegrable v w)

def firstPulse (ν σ g : ℝ) (G : Fin N → Fin N → ℝ) (a b : Fin N) (H t : ℝ)
    (i : Fin N) : ℝ :=
  expConv ν 0 (fun r ↦ pulseField σ g G a b H r 0 i) t

theorem firstPulse_continuous {ν σ g M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) (a b : Fin N) (H : ℝ) :
    Continuous (firstPulse ν σ g G a b H) := by
  apply continuous_pi
  intro i
  exact convolution_continuous_calendar ν 0
    (pulseField_integrable hσ hM G hrow hL a b H 0 i)

def firstPulsePath {ν σ g M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) (a b : Fin N) (H : ℝ) : C(ℝ, Fin N → ℝ) :=
  ⟨firstPulse ν σ g G a b H,firstPulse_continuous hσ hM G hrow hL a b H⟩

def secondPulse {ν σ g M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) (a b : Fin N) (H : ℝ) : C(ℝ, Fin N → ℝ) where
  toFun t i := expConv ν 0
    (fun r ↦ pulseField σ g G a b H r (firstPulse ν σ g G a b H r) i) t
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact convolution_continuous_calendar ν 0
      (pulseField_integrable hσ hM G hrow hL a b H
        (firstPulsePath (g := g) hσ hM G hrow hL a b H) i)

theorem firstPulse_bound {ν σ g M t : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 ≤ g) (hga : g ≤ 1 / 2) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) (a b : Fin N) (H : ℝ) :
    ‖firstPulse ν σ g G a b H t‖ ≤ 1/2-g := by
  have ha : 0 ≤ 1/2-g := by linarith
  have hb (r : ℝ) (i : Fin N) : |pulseField σ g G a b H r 0 i| ≤ 1/2-g := by
    dsimp only [pulseField]
    split_ifs <;> rw [field_zero hσ hg] <;>
      simp only [max_eq_left ha] <;> split_ifs <;>
      simp only [abs_of_nonneg ha,abs_zero,le_refl,ha]
  apply (pi_norm_le_iff_of_nonneg ha).mpr
  intro i
  have he := PageReductions.convolution_uniform_le hν ht ha
    (pulseField_integrable hσ hM G hrow hL a b H 0 i 0 t)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0:ℝ)) volume 0 t)
    (Filter.Eventually.of_forall fun r _ ↦ by simpa using hb r i)
  simpa only [firstPulse,expConv,zero_add,mul_zero,intervalIntegral.integral_zero,add_zero,
    sub_zero,Real.norm_eq_abs,ContinuousMap.zero_apply] using he

theorem secondPulse_first_error {ν σ g M t : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 ≤ g) (hga : g ≤ 1 / 2) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) (a b : Fin N) (H : ℝ) :
    ‖secondPulse (ν := ν) (g := g) hσ hM G hrow hL a b H t-
      firstPulse ν σ g G a b H t‖ ≤ (1/2-g)*rate N σ M := by
  have hL0 : 0 ≤ rate N σ M := by unfold rate; positivity
  have hbound (r : ℝ) (hr : r ∈ Icc 0 t) (i : Fin N) :
      |pulseField σ g G a b H r (firstPulse ν σ g G a b H r) i-
        pulseField σ g G a b H r 0 i| ≤ (1/2-g)*rate N σ M := by
    have hf (e : Fin N) := field_lipschitz hσ hM g G e hrow
      (firstPulse ν σ g G a b H r) 0
    have he (e : Fin N) := (norm_le_pi_norm
      (field σ g G e (firstPulse ν σ g G a b H r)-field σ g G e 0) i).trans
      ((hf e).trans (mul_le_mul_of_nonneg_left
        (by simpa only [sub_zero] using
          firstPulse_bound hν hσ hg hga hr.1 hM G hrow hL a b H) hL0))
    dsimp only [pulseField]
    split_ifs <;> simpa only [Real.norm_eq_abs,Pi.sub_apply,mul_comm] using he _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) hL0)).mpr
  intro i
  have he := PageReductions.convolution_uniform_le hν ht
    (mul_nonneg (by linarith : 0 ≤ 1/2-g) hL0)
    (pulseField_integrable hσ hM G hrow hL a b H
      (firstPulsePath (g := g) hσ hM G hrow hL a b H) i 0 t)
    (pulseField_integrable hσ hM G hrow hL a b H 0 i 0 t)
    (Filter.Eventually.of_forall fun r hr ↦ hbound r hr i)
  simpa only [secondPulse,firstPulse,firstPulsePath,ContinuousMap.coe_mk,
    ContinuousMap.zero_apply,Pi.sub_apply,Real.norm_eq_abs] using he

end
end MindFormal.A617Judgment.EpisodeFamily
