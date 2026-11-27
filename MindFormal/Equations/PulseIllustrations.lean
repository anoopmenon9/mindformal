import MindFormal.Equations.FirstCrossing
import MindFormal.Equations.Wear
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory

/-- 02.15 (15.1), 05.26 HW3: integrating the earlier pulse's exponentially
decaying trace against the later rectangular comparison pulse gives the exact
forward overlap, including a separating gap. These are comparison activities;
finite-rate filtering, both writer losses and recall margins remain separate. -/
theorem rectangular_trace_overlap (γ amplitude rate duration gap : ℝ) (hr : rate ≠ 0) :
    (∫ s in (0 : ℝ)..duration,
      γ * amplitude ^ 2 * (1 - Real.exp (-rate * duration)) *
        Real.exp (-rate * (gap + s))) =
    γ * amplitude ^ 2 / rate * (1 - Real.exp (-rate * duration)) ^ 2 *
      Real.exp (-rate * gap) := by
  let k := γ * amplitude ^ 2 * (1 - Real.exp (-rate * duration))
  have hd : ∀ t, HasDerivAt (fun s ↦ -(k / rate) * Real.exp (-rate * (gap + s)))
      (k * Real.exp (-rate * (gap + t))) t := by
    intro t
    convert (((hasDerivAt_id t).const_add gap).const_mul (-rate)).exp.const_mul
      (-(k / rate)) using 1
    · rfl
    · dsimp only [id_eq]
      field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous (fun t ↦ k * Real.exp (-rate * (gap + t)))).intervalIntegrable
      0 duration)
  change (∫ s in (0 : ℝ)..duration, k * Real.exp (-rate * (gap + s))) = _
  rw [hi]
  have he : Real.exp (-rate * (gap + duration)) =
      Real.exp (-rate * gap) * Real.exp (-rate * duration) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [he, add_zero]
  dsimp [k]
  ring

/-- 02.16 (16.2)-(16.3): a positive companion presence reduces every positive
shock contribution when the accumulated feedback is positive. The exact
integrand difference is retained, not replaced by a conclusion about pressing;
separable-presence approximation and finite shock sums still need their bounds. -/
theorem companion_kernel_gap (Q : ℝ) {η companion feedback weight : ℝ}
    (hη : 0 < η) (hc : 0 < companion) (hf : 0 < feedback) (hw : 0 < weight) :
    weight * Real.exp (-η * Q * feedback) -
      weight * Real.exp (-η * (Q + companion ^ 2) * feedback) =
      weight * Real.exp (-η * Q * feedback) *
        (1 - Real.exp (-η * companion ^ 2 * feedback)) ∧
    weight * Real.exp (-η * (Q + companion ^ 2) * feedback) <
      weight * Real.exp (-η * Q * feedback) := by
  have he : Real.exp (-η * (Q + companion ^ 2) * feedback) =
      Real.exp (-η * Q * feedback) * Real.exp (-η * companion ^ 2 * feedback) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · rw [he]
    ring
  · apply mul_lt_mul_of_pos_left _ hw
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos (mul_pos hη (sq_pos_of_pos hc)) hf]

/-- 02.17 (17.1): subtracting the second onset from the earliest time that
both readiness and the native pause permit gives the printed max formula.
Persistent readiness, first-response order and rival exclusion must separately
justify using these two times for the actual second response. -/
theorem second_response_latency (firstReady secondReady pause onset : ℝ) :
    max (firstReady + pause) (onset + secondReady) - onset =
      max secondReady (firstReady + pause - onset) := by
  rw [← max_sub_sub_right, add_sub_cancel_left, max_comm]

/-- 02.17: shortening the second onset cannot shorten its max-form latency.
This is the weak reference timing direction; the exact branches are specified
by the preceding max identity. Uncensored noisy means need separate bounds. -/
theorem second_response_delay {firstReady secondReady pause short long : ℝ}
    (h : short ≤ long) :
    max secondReady (firstReady + pause - long) ≤
      max secondReady (firstReady + pause - short) := by
  exact max_le_max le_rfl (by linarith)

/-- 02.18 (18.2): a strictly positive subthreshold preparation shortens the
correct reference response time by the printed logarithmic amount. The rival,
pretarget peak and native release margins are required separately for a task. -/
theorem priming_latency_gain {ν target prepared need : ℝ} (hν : 0 < ν)
    (hp : 0 < prepared) (hs : prepared < need) (hn : need < target) :
    passageTime ν target 0 need - passageTime ν target prepared need =
      Real.log (target / (target - prepared)) / ν ∧
    0 < passageTime ν target 0 need - passageTime ν target prepared need := by
  have ht : 0 < target := by linarith
  have ht_p : 0 < target - prepared := by linarith
  have ht_n : 0 < target - need := by linarith
  have he : passageTime ν target 0 need - passageTime ν target prepared need =
      Real.log (target / (target - prepared)) / ν := by
    simp only [passageTime, sub_zero,
      Real.log_div ht.ne' ht_n.ne', Real.log_div ht_p.ne' ht_n.ne',
      Real.log_div ht.ne' ht_p.ne']
    ring
  refine ⟨he, ?_⟩
  rw [he]
  apply div_pos _ hν
  apply Real.log_pos
  exact (one_lt_div ht_p).mpr (by linarith)

/-- 02.18 (18.3): the visibility-equation identity retains the light's own
contribution to the full pool. Nonzero floor, gain, fraction and one minus
share suffice for this algebraic identity. Physical positive-branch conditions
and the inverse-duration approximation require further checks. -/
theorem visibility_intensity_identity {floor gain g awareness fraction : ℝ}
    (hf : floor ≠ 0) (hg : gain ≠ 0) (hF : fraction ≠ 0)
    (hd : 1 - g - awareness / fraction ≠ 0) :
    let intensity := floor / gain * (g + awareness / fraction) /
      (1 - g - awareness / fraction)
    (gain * intensity / (floor + gain * intensity) - g) * fraction = awareness := by
  dsimp only
  let share := g + awareness / fraction
  have hd' : 1 - share ≠ 0 := by
    intro hz
    apply hd
    calc
      _ = 1 - share := by dsimp [share]; ring
      _ = 0 := hz
  have hden : 1 - g - awareness / fraction = 1 - share := by dsimp [share]; ring
  rw [hden]
  change (gain * (floor / gain * share / (1 - share)) /
    (floor + gain * (floor / gain * share / (1 - share))) - g) * fraction = awareness
  have hp : floor + gain * (floor / gain * share / (1 - share)) = floor / (1 - share) := by
    field_simp
    ring
  have hs : gain * (floor / gain * share / (1 - share)) /
      (floor + gain * (floor / gain * share / (1 - share))) = share := by
    rw [hp]
    field_simp
  rw [hs]
  dsimp [share]
  field_simp
  ring

/-- 03.18 FR3: at a common positive action requirement, confidence leads
are ordered exactly opposite to rival/answer target ratios. Faster crossing
alone therefore does not order confidence. Native noisy rating groups need
their own preparation, preservation and conditional failure bounds. -/
theorem confidence_ratio_order {need a b c d : ℝ} (hh : 0 < need) :
    need * (1 - b / a) < need * (1 - d / c) ↔ d / c < b / a := by
  rw [mul_lt_mul_iff_right₀ hh]
  constructor <;> intro h <;> linarith

end
end MindFormal
