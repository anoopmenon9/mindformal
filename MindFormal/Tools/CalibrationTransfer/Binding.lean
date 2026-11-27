import MindFormal.Tools.CalibrationScale.Binary
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open CalibrationScale

/-- The denominator and read in the labelled binding-dominant comparison. -/
def tiltDen (μ p : ℝ) : ℝ := p * (1 - μ) + (1 - p) * μ

def tilt (μ p : ℝ) : ℝ := p * (1 - μ) / tiltDen μ p

def bindingRare (c μ p : ℝ) : ℝ := c * (p / μ)
def bindingOther (c μ p : ℝ) : ℝ := c * ((1 - p) / (1 - μ))

theorem tiltDen_pos {μ p : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1)
    (hp : 0 < p) (hp1 : p < 1) : 0 < tiltDen μ p :=
  add_pos (mul_pos hp (sub_pos.mpr hμ1)) (mul_pos (sub_pos.mpr hp1) hμ)

theorem binding_ratio {c μ p : ℝ} (hc : 0 < c) (hμ : 0 < μ) (hμ1 : μ < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    0 < bindingRare c μ p ∧ 0 < bindingOther c μ p ∧
      bindingRare c μ p / (bindingRare c μ p + bindingOther c μ p) = tilt μ p := by
  have hX : 0 < bindingRare c μ p := mul_pos hc (div_pos hp hμ)
  have hY : 0 < bindingOther c μ p := mul_pos hc (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hμ1))
  refine ⟨hX, hY, ?_⟩
  have hd := tiltDen_pos hμ hμ1 hp hp1
  apply (div_eq_iff (add_pos hX hY).ne').mpr
  unfold bindingRare bindingOther tilt
  field_simp [hμ.ne', (sub_pos.mpr hμ1).ne', hd.ne']
  unfold tiltDen
  ring

theorem tilt_discrepancy {μ p : ℝ} (hd : tiltDen μ p ≠ 0) :
    tilt μ p - p = p * (1 - p) * (1 - 2 * μ) / tiltDen μ p := by
  unfold tilt
  field_simp
  unfold tiltDen
  ring

theorem tilt_upward {μ p : ℝ} (hμ : 0 < μ) (hμh : μ < 1 / 2)
    (hp : 0 < p) (hp1 : p < 1) : p < tilt μ p := by
  have hd := tiltDen_pos hμ (by linarith) hp hp1
  have he := tilt_discrepancy hd.ne'
  have hn : 0 < p * (1 - p) * (1 - 2 * μ) :=
    mul_pos (mul_pos hp (by linarith)) (by linarith)
  have hh := div_pos hn hd
  linarith

theorem tilt_balanced (p : ℝ) : tilt (1 / 2) p = p := by
  unfold tilt tiltDen
  ring_nf

/-- This is an external one-scale diagnostic for the labelled activities;
the original linear instrument is never replaced by their ratio. -/
theorem binding_best {c μ p : ℝ} (hc : 0 < c) (hμ : 0 < μ) (hμ1 : μ < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    binaryError (bindingRare c μ p) (bindingOther c μ p) p
        (1 / (bindingRare c μ p + bindingOther c μ p)) = |tilt μ p - p| ∧
      ∀ ρ : ℝ, |tilt μ p - p| ≤
        binaryError (bindingRare c μ p) (bindingOther c μ p) p ρ := by
  obtain ⟨hX, hY, hr⟩ := binding_ratio hc hμ hμ1 hp hp1
  have hb := binary_best (p := p) hX.le hY.le (add_pos hX hY)
  simpa only [hr] using hb.2

/-- The flight table has the declared evidence and outcome prevalences,
including its unreported evidence row. -/
theorem flight_table :
    (1 / 10 : ℝ) * (1 / 2) + (1 - 1 / 10) * (1 / 18) = 1 / 10 ∧
      tilt (1 / 10) (1 / 2) = 9 / 10 ∧
      tilt (1 / 10) (1 / 2) - 1 / 2 = 2 / 5 := by
  norm_num [tilt, tiltDen]

theorem flight_read {c : ℝ} (hc : 0 < c) :
    bindingRare c (1 / 10) (1 / 2) = 9 * bindingOther c (1 / 10) (1 / 2) ∧
      binaryError (bindingRare c (1 / 10) (1 / 2))
        (bindingOther c (1 / 10) (1 / 2)) (1 / 2)
        (1 / (bindingRare c (1 / 10) (1 / 2) + bindingOther c (1 / 10) (1 / 2))) = 2 / 5 ∧
      ∀ ρ : ℝ, 2 / 5 ≤ binaryError (bindingRare c (1 / 10) (1 / 2))
        (bindingOther c (1 / 10) (1 / 2)) (1 / 2) ρ := by
  have hb := binding_best hc (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (1 / 10 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  norm_num [tilt, tiltDen] at hb
  refine ⟨?_, by simpa only [one_div] using hb⟩
  unfold bindingRare bindingOther
  ring

end
end MindFormal.CalibrationTransfer
