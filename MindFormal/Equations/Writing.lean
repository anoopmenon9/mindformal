import MindFormal.Equations.FirstCrossing
set_option linter.style.header false

namespace MindFormal
noncomputable section
open scoped BigOperators

/-- The complete Equation II bracket before its positive common write gain. -/
def writerFactor (β presence activity error weight : ℝ) : ℝ :=
  (1 - β) * presence * error + β * activity * (presence - weight)

/-- 05.21, 05.26 HW1: separating one relation from its full prediction row
gives forcing minus loss times that relation. The residual includes every
other column. Both correction and binding writers remain in the identity. -/
theorem writer_forcing_loss (β p source receiver e residual w : ℝ) :
    writerFactor β p receiver (e - w * source - residual) w =
      p * ((1 - β) * (e - residual) + β * receiver) -
        ((1 - β) * p * source + β * receiver) * w := by
  dsimp [writerFactor]
  ring

/-- 05.21: a strictly positive surprise gain preserves the complete writer's
sign, including zero. A larger gain is not itself evidence of positive writing. -/
theorem writer_gain_sign {gain factor : ℝ} (hg : 0 < gain) :
    (0 < gain * factor ↔ 0 < factor) ∧
    (gain * factor < 0 ↔ factor < 0) ∧ (gain * factor = 0 ↔ factor = 0) := by
  exact ⟨mul_pos_iff_of_pos_left hg,
    ⟨fun h ↦ lt_of_not_ge (fun hf ↦ (not_le_of_gt h) (mul_nonneg hg.le hf)),
      mul_neg_of_pos_of_neg hg⟩,
    mul_eq_zero_iff_left hg.ne'⟩

/-- 04.28, 05.21.
If the complete writer bracket is at least a nonnegative bound and its gain is at least a
nonnegative minimum, their product is at least the product of those two bounds. This is the
lower-product algebra used in 04.28 and 05.21; it includes a zero bracket bound. -/
theorem writer_drift_lower {gain minimum factor bound : ℝ}
    (hm : 0 ≤ minimum) (hg : minimum ≤ gain) (hb : 0 ≤ bound) (hf : bound ≤ factor) :
    minimum * bound ≤ gain * factor := by
  exact mul_le_mul hg hf hb (hm.trans hg)

/-- 05.21: the difference between two constant-gain writing references is
the remaining distance to their common equilibrium times an exponential
difference. Both references start at the same value; this is not a noisy identity. -/
theorem gain_reference_difference (high low decay target start t : ℝ) :
    referenceActivity (high * decay) target start t -
      referenceActivity (low * decay) target start t =
    (target - start) * (Real.exp (-low * decay * t) - Real.exp (-high * decay * t)) := by
  dsimp [referenceActivity]
  simp only [neg_mul]
  ring

/-- 05.25: with positive baseline numerator, remaining pool and cue activity,
and a positive changed pool, the new pool share helps exactly when the cue link
exceeds the printed full-pool threshold. For clipped targets the paper additionally
requires both targets active; this theorem states the underlying share comparison. -/
theorem reinstatement_threshold {J R Y link U load : ℝ}
    (hJ : 0 < J) (hR : 0 < R) (hY : 0 < Y)
    (hpool : 0 < J + R + Y * link + U + load) :
    J / (J + R) < (J + Y * link + U) / (J + R + Y * link + U + load) ↔
      (J * load / R - U) / Y < link := by
  rw [div_lt_div_iff₀ (by linarith : 0 < J + R) hpool,
    div_lt_iff₀ hY, sub_lt_iff_lt_add, div_lt_iff₀ hR]
  constructor <;> intro h <;> nlinarith

/-- 05.25, 05.26.
For fixed presences, activities and real coefficients for receiver activity, drive, gain and
binding, with nonzero full-row damping, the displayed zero-start row formula satisfies each
coordinate's complete Equation II derivative at every real time. The damping sums every
presence-times-activity product, and this constant-coefficient solution identity is the part
used in 05.25 and 05.26 HW4. -/
theorem full_row_solution {C : Type*} [Fintype C] (presence activity : C → ℝ)
    (β receiver input gain : ℝ) (hd : β * receiver +
      (1 - β) * ∑ j, presence j * activity j ≠ 0) (i : C) (t : ℝ) :
    let forcing := (1 - β) * input + β * receiver
    let decay := β * receiver + (1 - β) * ∑ j, presence j * activity j
    let row := fun t j ↦ presence j * referenceActivity (gain * decay) (forcing / decay) 0 t
    HasDerivAt (fun s ↦ row s i)
      (gain * writerFactor β (presence i) receiver
        (input - ∑ j, row t j * activity j) (row t i)) t := by
  dsimp only
  have hs : ∑ j, presence j * referenceActivity
      (gain * (β * receiver + (1 - β) * ∑ j, presence j * activity j))
      (((1 - β) * input + β * receiver) /
        (β * receiver + (1 - β) * ∑ j, presence j * activity j)) 0 t * activity j =
    (∑ j, presence j * activity j) * referenceActivity
      (gain * (β * receiver + (1 - β) * ∑ j, presence j * activity j))
      (((1 - β) * input + β * receiver) /
        (β * receiver + (1 - β) * ∑ j, presence j * activity j)) 0 t := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  convert (referenceActivity_solves
    (gain * (β * receiver + (1 - β) * ∑ j, presence j * activity j))
    (((1 - β) * input + β * receiver) /
      (β * receiver + (1 - β) * ∑ j, presence j * activity j)) 0 t).const_mul (presence i) using 1
  rw [hs]
  dsimp [writerFactor]
  field_simp
  ring

end
end MindFormal
