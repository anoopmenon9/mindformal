import MindFormal.Chapters.Ch15.DelayWrites
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The finite weighted sum in (2.4), for the original moving activity. -/
theorem linear_presence_trace (G : PhysicalGlobalData N n T Λ) (theta : Λ → ℝ)
    (linear : ∀ r, G.data.presence r = ∑ l, theta l * r l)
    (rates : ∀ l, 0 < G.data.rate l) (i j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    G.p H i - G.p H j =
      (∑ l, theta l * (G.r 0 i l - G.r 0 j l) * Real.exp (-G.data.rate l * H)) +
        ∫ s in (0 : ℝ)..H, (∑ l, theta l * G.data.rate l *
          Real.exp (-G.data.rate l * (H - s))) * (G.x s i - G.x s j) := by
  have hc (l : Λ) : Continuous (fun s ↦ theta l * G.data.rate l *
      Real.exp (-G.data.rate l * (H - s)) * (G.x s i - G.x s j)) := by
    have hi : Continuous (fun s ↦ G.x s i) := by
      change Continuous (fun s ↦ G.state s (.inr (.inl i)))
      exact (continuous_apply _).comp G.state.continuous
    have hj : Continuous (fun s ↦ G.x s j) := by
      change Continuous (fun s ↦ G.state s (.inr (.inl j)))
      exact (continuous_apply _).comp G.state.continuous
    fun_prop
  change G.data.presence (fun l ↦ G.r H i l) - G.data.presence (fun l ↦ G.r H j l) = _
  rw [linear, linear, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, trace_difference_formula G i j _ hH (rates _), mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    ring
  · simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum
      (fun l _ ↦ (hc l).intervalIntegrable 0 H)]
    apply Finset.sum_congr rfl
    intro l _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring

/-- (2.5) has the exact time - dependent decay constant, with all activity
allowed to move inside its declared difference bound. -/
theorem trace_activity_error (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    (l : Λ) {H dx : ℝ} (hH : 0 ≤ H) (hr : 0 < G.data.rate l)
    (bound : ∀ s ∈ Icc (0 : ℝ) H, |G.x s i - G.x s j| ≤ dx) :
    |G.r H i l - G.r H j l -
      (G.r 0 i l - G.r 0 j l) * Real.exp (-G.data.rate l * H)| ≤
        dx * (1 - Real.exp (-G.data.rate l * H)) := by
  rw [trace_difference_formula G i j l hH hr]
  simp only [add_sub_cancel_left, abs_mul, abs_of_pos hr]
  calc
    _ ≤ G.data.rate l * ∫ s in (0 : ℝ)..H,
        Real.exp (-G.data.rate l * (H - s)) * |G.x s i - G.x s j| := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      refine (intervalIntegral.abs_integral_le_integral_abs hH).trans (le_of_eq ?_)
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ G.data.rate l * ∫ s in (0 : ℝ)..H,
        Real.exp (-G.data.rate l * (H - s)) * dx := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      apply intervalIntegral.integral_mono_on hH
      · have hi : Continuous (fun s ↦ G.x s i) := by
          change Continuous (fun s ↦ G.state s (.inr (.inl i)))
          exact (continuous_apply _).comp G.state.continuous
        have hj : Continuous (fun s ↦ G.x s j) := by
          change Continuous (fun s ↦ G.state s (.inr (.inl j)))
          exact (continuous_apply _).comp G.state.continuous
        exact (by fun_prop : Continuous (fun s ↦ Real.exp (-G.data.rate l * (H - s)) *
          |G.x s i - G.x s j|)).intervalIntegrable 0 H
      · exact (by fun_prop : Continuous (fun s ↦
          Real.exp (-G.data.rate l * (H - s)) * dx)).intervalIntegrable 0 H
      · intro s hs
        exact mul_le_mul_of_nonneg_left (bound s hs) (Real.exp_pos _).le
    _ = _ := by
      rw [intervalIntegral.integral_mul_const]
      rw [← mul_assoc, expKernel_integral hr H]
      ring

/-- (2.5) for the whole linear presence, with the finite horizon family
summed before any reduction to the two entering modes. -/
theorem presence_activity_error (G : PhysicalGlobalData N n T Λ) (theta : Λ → ℝ)
    (linear : ∀ r, G.data.presence r = ∑ l, theta l * r l)
    (positive : ∀ l, 0 ≤ theta l) (rates : ∀ l, 0 < G.data.rate l)
    (i j : Fin N) {H dx : ℝ} (hH : 0 ≤ H)
    (bound : ∀ s ∈ Icc (0 : ℝ) H, |G.x s i - G.x s j| ≤ dx) :
    |G.p H i - G.p H j -
      ∑ l, theta l * (G.r 0 i l - G.r 0 j l) * Real.exp (-G.data.rate l * H)| ≤
        dx * ∑ l, theta l * (1 - Real.exp (-G.data.rate l * H)) := by
  have he : G.p H i - G.p H j -
      ∑ l, theta l * (G.r 0 i l - G.r 0 j l) * Real.exp (-G.data.rate l * H) =
      ∑ l, theta l * (G.r H i l - G.r H j l -
        (G.r 0 i l - G.r 0 j l) * Real.exp (-G.data.rate l * H)) := by
    change G.data.presence (fun l ↦ G.r H i l) -
      G.data.presence (fun l ↦ G.r H j l) - _ = _
    rw [linear, linear, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro l _
  rw [abs_mul, abs_of_nonneg (positive l)]
  have h := mul_le_mul_of_nonneg_left (trace_activity_error G i j l hH (rates l) bound)
    (positive l)
  nlinarith

/-- The integrated two entering modes give the finite - duration expression
(2.6); their full moving - activity error remains separate. -/
theorem delay_integral {U V fast slow : ℝ} (hf : 0 < fast) (hs : 0 < slow)
    (duration delay : ℝ) :
    (∫ t in delay..delay + duration,
      U * Real.exp (-fast * t) - V * Real.exp (-slow * t)) =
        delayContribution U V fast slow duration delay := by
  have hint (rate : ℝ) (hr : 0 < rate) :
      (∫ t in delay..delay + duration, Real.exp (-rate * t)) =
        (1 - Real.exp (-rate * duration)) / rate * Real.exp (-rate * delay) := by
    have hd (t : ℝ) (_ : t ∈ uIcc delay (delay + duration)) :
        HasDerivAt (fun t ↦ -Real.exp (-rate * t) / rate) (Real.exp (-rate * t)) t := by
      convert ((((hasDerivAt_id t).const_mul (-rate)).exp).neg.div_const rate) using 1
      · funext w
        dsimp
      · dsimp
        field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t ↦ Real.exp (-rate * t)).intervalIntegrable _ _)]
    rw [show -rate * (delay + duration) = -rate * duration + -rate * delay by ring, Real.exp_add]
    ring
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t ↦ U * Real.exp (-fast * t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t ↦ V * Real.exp (-slow * t)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hint fast hf, hint slow hs]
  unfold delayContribution
  ring

/-- (2.7), allowing time - dependent exposure and surprise - response error bills.
The exact integral of the pointwise complete paired write is bounded. -/
theorem integrated_write_error {start finish zeta : ℝ} (ht : start ≤ finish)
    (C0 C1 K0 K1 leading dC dK dDelta boundK : ℝ → ℝ)
    (integrable : IntervalIntegrable (fun t ↦ C1 t * K1 t - C0 t * K0 t - zeta * leading t)
      volume start finish)
    (bill : IntervalIntegrable (fun t ↦ |zeta| * dC t + dK t * (|leading t| + dC t) +
      boundK t * dDelta t) volume start finish)
    (hc : ∀ t ∈ Icc start finish, |C0 t - leading t| ≤ dC t)
    (hk : ∀ t ∈ Icc start finish, |(K1 t - K0 t) - zeta| ≤ dK t)
    (he : ∀ t ∈ Icc start finish, |C1 t - C0 t| ≤ dDelta t)
    (hb : ∀ t ∈ Icc start finish, |K1 t| ≤ boundK t) :
    |∫ t in start..finish, C1 t * K1 t - C0 t * K0 t - zeta * leading t| ≤
      ∫ t in start..finish, |zeta| * dC t + dK t * (|leading t|+dC t) + boundK t * dDelta t := by
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
  exact intervalIntegral.integral_mono_on ht integrable.abs bill (fun t h ↦
    paired_write_error (hc t h) (hk t h) (he t h) (hb t h))

/-- The coefficients in (2.6) give (2.4)--(2.7)'s explicit finite - duration
crossover. Both signs and equality are retained for every delay. -/
theorem finite_duration_crossover {U V fast slow duration : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hs : 0 < slow) (hfs : slow < fast)
    (hd : 0 < duration) (delay : ℝ) :
    let A := U * (1 - Real.exp (-fast * duration)) / fast
    let B := V * (1 - Real.exp (-slow * duration)) / slow
    (0 < delayContribution U V fast slow duration delay ↔
      delay < crossoverDelay A B fast slow) ∧
    (delayContribution U V fast slow duration delay = 0 ↔
      delay = crossoverDelay A B fast slow) ∧
    (delayContribution U V fast slow duration delay < 0 ↔
      crossoverDelay A B fast slow < delay) ∧
    (0 < crossoverDelay A B fast slow ↔ B < A) := by
  have hf := hs.trans hfs
  have coeff (rate : ℝ) (hr : 0 < rate) : 0 < 1 - Real.exp (-rate * duration) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hd
  exact delay_crossover (div_pos (mul_pos hU (coeff fast hf)) hf)
    (div_pos (mul_pos hV (coeff slow hs)) hs) hfs delay

end
end MindFormal.Transactions
