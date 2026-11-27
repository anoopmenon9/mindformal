import MindFormal.Equations.Variation
import MindFormal.Equations.LearningIllustrations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- SW1 (SW6): the exact useful-share derivative is the positive share
factor times the difference of proportional input rates. Both inputs are
complete moving inputs. Subtracting the fixed need and offset preserves this
derivative on an active branch; clipping edges require a directional argument. -/
theorem useful_share_derivative (J L : ℝ → ℝ) {t dJ dL : ℝ}
    (hJ : HasDerivAt J dJ t) (hL : HasDerivAt L dL t)
    (hjp : 0 < J t) (hlp : 0 < L t) :
    HasDerivAt (fun s ↦ J s / (J s + L s))
      (J t * L t / (J t + L t) ^ 2 * (dJ / J t - dL / L t)) t := by
  have hd := hJ.div (hJ.add hL) (ne_of_gt (add_pos hjp hlp))
  convert hd using 1
  dsimp only [Pi.add_apply]
  field_simp
  ring

/-- SW1 (SW6): positive useful and competing inputs make the share slope
strictly positive exactly when useful input grows proportionally faster.
This is the active-branch reference sign, not a monotonicity statement for
individual noisy increments or a finite-duration awareness guarantee. -/
theorem useful_share_slope_sign {J L dJ dL : ℝ} (hJ : 0 < J) (hL : 0 < L) :
    0 < J * L / (J + L) ^ 2 * (dJ / J - dL / L) ↔ dL / L < dJ / J := by
  have hc : 0 < J * L / (J + L) ^ 2 :=
    div_pos (mul_pos hJ hL) (sq_pos_of_pos (add_pos hJ hL))
  rw [mul_pos_iff_of_pos_left hc, sub_pos]

/-- SW1 (SW6): the log reserve is positive exactly when the complete clipped
target exceeds a positive need. This includes the inactive target case without
differentiating at the clipping edge. Positive useful input and a needed share
strictly between zero and one are essential for this logarithmic form. -/
theorem reserve_target_sign {J L g need : ℝ} (hJ : 0 < J) (hL : 0 < L)
    (hn : 0 < need) (hq : 0 < g + need) (hq1 : g + need < 1) :
    0 < Real.log ((1 - (g + need)) * J / ((g + need) * L)) ↔
      need < max (J / (J + L) - g) 0 := by
  have hd := mul_pos hq hL
  rw [Real.log_pos_iff (le_of_lt (div_pos (mul_pos (sub_pos.mpr hq1) hJ) hd)),
    one_lt_div hd, lt_max_iff]
  have hfalse : ¬need < 0 := not_lt.mpr hn.le
  rw [or_iff_left hfalse, lt_sub_iff_add_lt, lt_div_iff₀ (add_pos hJ hL)]
  constructor <;> intro h <;> nlinarith

/-- SW1 (SW6): differentiating the exact log reserve retains both useful
and other-input rates. The calculation is on a differentiable positive-input
branch at a fixed mode; mode jumps and absolutely continuous stitching are
separate accounting obligations. -/
theorem log_reserve_derivative (J L : ℝ → ℝ) {t dJ dL q : ℝ}
    (hJ : HasDerivAt J dJ t) (hL : HasDerivAt L dL t)
    (hjp : 0 < J t) (hlp : 0 < L t) (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun s ↦ Real.log ((1 - q) * J s / (q * L s)))
      (dJ / J t - dL / L t) t := by
  have hd := ((hJ.const_mul (1 - q)).div (hL.const_mul q)
    (mul_ne_zero hq.ne' hlp.ne')).log
    (ne_of_gt (div_pos (mul_pos (sub_pos.mpr hq1) hjp) (mul_pos hq hlp)))
  convert hd using 1
  dsimp only [Pi.div_apply]
  field_simp [show 1 - q ≠ 0 by linarith]

/-- SW1 (SW7): the complete raw-input product rule includes drive and residue
rates, every relation write and every activity change in the incoming row.
The supplied write rates must be II's full rates; the formula does not certify
them by itself. Native mode jumps require their finite input changes as well. -/
theorem complete_input_derivative {I : Type*} [Fintype I]
    (drive residue : ℝ → ℝ) (W x target : I → ℝ → ℝ)
    (write : I → ℝ) {t dDrive dResidue ν : ℝ}
    (hd : HasDerivAt drive dDrive t) (hr : HasDerivAt residue dResidue t)
    (hW : ∀ i, HasDerivAt (W i) (write i) t)
    (hx : ∀ i, HasDerivAt (x i) (ν * (target i t - x i t)) t) :
    HasDerivAt (fun s ↦ drive s + residue s + ∑ i, W i s * x i s)
      (dDrive + dResidue + ∑ i, (write i * x i t + W i t * ν * (target i t - x i t))) t := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ (hW i).mul (hx i))
  have hall := (hd.add hr).add hs
  convert hall using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- SW1 (SW8): complete proportional-rate bounds give two straight bounds
on a single cue's log reserve throughout a differentiable reference interval.
No endpoint-only monotonicity or uncharged mode change is used. A finite family
still needs the last-crossing construction and its native availability checks. -/
theorem reserve_loss_envelope {H low high : ℝ} (hH : 0 ≤ H) (reserve rate : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc 0 H, HasDerivAt reserve (rate t) t)
    (hb : ∀ t ∈ Set.Icc 0 H, -high ≤ rate t ∧ rate t ≤ -low) :
    reserve 0 - high * H ≤ reserve H ∧ reserve H ≤ reserve 0 - low * H := by
  have hline (a : ℝ) : ∀ t ∈ Set.Icc 0 H,
      HasDerivAt (fun s ↦ reserve 0 - a * s) (-a) t := by
    intro t _
    simpa using ((hasDerivAt_id t).const_mul a).const_sub (reserve 0)
  constructor
  · exact derivative_upper hH (hline high) hd (fun t ht ↦ (hb t ht).1) (by simp)
  · exact derivative_upper hH hd (hline low) (fun t ht ↦ (hb t ht).2) (by simp)

/-- SW1 (SW8): any zero of a reserve with certified negative rate bounds
lies between its two displayed loss clocks. This proves the time bounds at a
supplied crossing; existence, earliestness and taking the last of a finite
cue family are not silently assumed to follow from the algebra alone. -/
theorem reserve_zero_bracket {H low high : ℝ} (hH : 0 ≤ H) (hl : 0 < low) (hu : 0 < high)
    (reserve rate : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc 0 H, HasDerivAt reserve (rate t) t)
    (hb : ∀ t ∈ Set.Icc 0 H, -high ≤ rate t ∧ rate t ≤ -low)
    (hz : reserve H = 0) : reserve 0 / high ≤ H ∧ H ≤ reserve 0 / low := by
  have he := reserve_loss_envelope hH reserve rate hd hb
  rw [hz] at he
  constructor
  · apply (div_le_iff₀ hu).mpr
    nlinarith [he.1]
  · apply (le_div_iff₀ hl).mpr
    nlinarith [he.2]

/-- SW1 (SW10): an exact positive excess load falls below a positive surviving
allowance precisely after its logarithmic clock. For nonnegative break ages
the infimum is the positive part of this clock; the zero-excess branch and
full learned support/load envelopes are separate. Equality is not strict reach. -/
theorem fading_load_clock {excess allowance rate t : ℝ}
    (he : 0 < excess) (ha : 0 < allowance) (hr : 0 < rate) :
    excess * Real.exp (-rate * t) < allowance ↔ Real.log (excess / allowance) / rate < t := by
  have hp := Real.exp_pos (rate * t)
  rw [show -rate * t = -(rate * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_iff₀ hp, div_lt_iff₀ hr, Real.log_lt_iff_lt_exp (div_pos he ha), div_lt_iff₀ ha]
  rw [mul_comm t rate]
  constructor <;> intro h <;> nlinarith

end
end MindFormal
