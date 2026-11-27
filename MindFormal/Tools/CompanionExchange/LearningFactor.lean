import Mathlib

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory

def learningLog (η τ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  η/2 * ((p t)^2 - (p 0)^2) - η/τ * ∫ s in (0 : ℝ)..t, (p s)^2

def learningFactor (η τ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (learningLog η τ p t)

theorem learningFactor_zero (η τ : ℝ) (p : ℝ → ℝ) : learningFactor η τ p 0 = 1 := by
  simp [learningFactor, learningLog]

theorem learningFactor_positive (η τ : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    0 < learningFactor η τ p t := Real.exp_pos _

theorem learningFactor_continuous (η τ : ℝ) {p : ℝ → ℝ} (hp : Continuous p) :
    Continuous (learningFactor η τ p) := by
  have hc : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, (p s)^2) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ (hp.pow 2).intervalIntegrable _ _) 0
  exact Real.continuous_exp.comp
    ((((hp.pow 2).sub (continuous_const (y := (p 0)^2))).const_mul (η/2)).sub
      (hc.const_mul (η/τ)))

/-- The entire III coefficient is retained, including the presence derivative. -/
theorem learningFactor_derivative (η τ : ℝ) {p : ℝ → ℝ} (hp : Continuous p)
    {t p' : ℝ} (hd : HasDerivAt p p' t) :
    HasDerivAt (learningFactor η τ p)
      (η * p t * (p' - p t/τ) * learningFactor η τ p t) t := by
  have hsq := hd.pow 2
  have hi := intervalIntegral.integral_hasDerivAt_right ((hp.pow 2).intervalIntegrable 0 t)
    ((hp.pow 2).stronglyMeasurableAtFilter _ _) (hp.pow 2).continuousAt
  have h := (((hsq.sub_const ((p 0)^2)).const_mul (η/2)).sub
    (hi.const_mul (η/τ))).exp
  change HasDerivAt (fun x ↦ Real.exp (η/2*((p x)^2-(p 0)^2) -
    η/τ*∫ s in (0 : ℝ)..x, (p s)^2)) _ t
  convert h using 1
  dsimp only [learningFactor, learningLog, Pi.pow_apply, Pi.sub_apply]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem learningLog_integral (η τ : ℝ) (p p' : ℝ → ℝ)
    (hp : Continuous p) (hp' : Continuous p')
    (hd : ∀ s, HasDerivAt p (p' s) s) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, η * p s * (p' s - p s/τ)) = learningLog η τ p t := by
  have hder (s : ℝ) : HasDerivAt (learningLog η τ p)
      (η * p s * (p' s - p s/τ)) s := by
    have hi := intervalIntegral.integral_hasDerivAt_right ((hp.pow 2).intervalIntegrable 0 s)
      ((hp.pow 2).stronglyMeasurableAtFilter _ _) (hp.pow 2).continuousAt
    have hh := ((((hd s).pow 2).sub_const ((p 0)^2)).const_mul (η/2)).sub
      (hi.const_mul (η/τ))
    change HasDerivAt (learningLog η τ p)
      (η/2 * ((2 : ℕ) * (p s)^(2-1) * p' s) - η/τ * (p s)^2) s at hh
    convert hh using 1
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hc : Continuous (fun s ↦ η * p s * (p' s - p s/τ)) :=
    (hp.const_mul η).mul (hp'.sub (hp.div_const τ))
  simpa [learningLog] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hder s) (hc.intervalIntegrable 0 t)

theorem learningFactor_bounds {η τ H : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    {p : ℝ → ℝ} (hp : Continuous p) (bounded : ∀ s ∈ Icc 0 H, p s ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    Real.exp (-η/2 - η/τ*H) ≤ learningFactor η τ p t ∧
      learningFactor η τ p t ≤ Real.exp (η/2) := by
  have h0 := bounded 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have hpt := bounded t ht
  have hi0 : 0 ≤ ∫ s in (0 : ℝ)..t, (p s)^2 :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ ↦ sq_nonneg _)
  have hi1 : (∫ s in (0 : ℝ)..t, (p s)^2) ≤ H := by
    have hi := intervalIntegral.integral_mono_on ht.1 ((hp.pow 2).intervalIntegrable 0 t)
      (intervalIntegrable_const (μ := volume) (a := 0) (b := t) (c := (1 : ℝ)))
      (fun s hs ↦ by
        have hb := bounded s ⟨hs.1, hs.2.trans ht.2⟩
        change (p s)^2 ≤ 1
        nlinarith [hb.1, hb.2])
    simpa using hi.trans (by simpa using ht.2)
  have hr : 0 ≤ η/τ := (div_pos hη hτ).le
  have hs0 : (p 0)^2 ≤ 1 := by nlinarith [h0.1, h0.2]
  have hst : (p t)^2 ≤ 1 := by nlinarith [hpt.1, hpt.2]
  have hslo : -η/2 ≤ η/2*((p t)^2-(p 0)^2) := by
    nlinarith [mul_nonneg hη.le (sq_nonneg (p t)),
      mul_le_mul_of_nonneg_left hs0 hη.le]
  have hshi : η/2*((p t)^2-(p 0)^2) ≤ η/2 := by
    nlinarith [mul_nonneg hη.le (sq_nonneg (p 0)),
      mul_le_mul_of_nonneg_left hst hη.le]
  constructor <;> apply Real.exp_le_exp.mpr <;> dsimp only [learningLog] <;>
    linarith [mul_le_mul_of_nonneg_left hi1 hr, mul_nonneg hr hi0]

def varianceClock (η τ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  (learningFactor η τ p t)^2 * ∫ s in (0 : ℝ)..t, (learningFactor η τ p s)⁻¹^2

theorem varianceClock_positive (η τ : ℝ) {p : ℝ → ℝ} (hp : Continuous p)
    {t : ℝ} (ht : 0 < t) : 0 < varianceClock η τ p t := by
  have hc := (learningFactor_continuous η τ hp).inv₀
    (fun s ↦ ne_of_gt (learningFactor_positive η τ p s))
  have hi := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hc.pow 2).intervalIntegrable 0 t)
    (fun s _ ↦ sq_pos_of_pos (inv_pos.mpr (learningFactor_positive η τ p s))) ht
  exact mul_pos (sq_pos_of_pos (learningFactor_positive η τ p t)) hi

end
end MindFormal.CompanionExchange
