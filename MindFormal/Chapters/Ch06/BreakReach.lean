import MindFormal.Chapters.Ch06.SearchContinuation
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- SB1 SB1: for a finite set of contributors, differentiable drive and
residue at t, every incoming link differentiable with the displayed full II
write, and every activity differentiable with I's ν(target-x), the complete
input has the displayed derivative. Gain, binding fraction, presences, targets
and entering values are arbitrary evaluated reals. This proves the reference
product rule with both writers; it does not prove stochastic covariance or jumps. -/
theorem break_complete_input {I : Type*} [Fintype I]
    (drive residue : ℝ → ℝ) (W x target : I → ℝ → ℝ) (C : I → ℝ)
    {t dDrive dResidue ν gain β receiver : ℝ}
    (hd : HasDerivAt drive dDrive t) (hr : HasDerivAt residue dResidue t)
    (hW : ∀ i, HasDerivAt (W i)
      (gain * ((1 - β) * C i * (drive t - ∑ j, W j t * x j t) + β * receiver * (C i - W i t))) t)
    (hx : ∀ i, HasDerivAt (x i) (ν * (target i t - x i t)) t) :
    HasDerivAt (fun s ↦ drive s + residue s + ∑ i, W i s * x i s)
      (dDrive + dResidue + ∑ i,
        (gain * ((1 - β) * C i * (drive t - ∑ j, W j t * x j t)
          + β * receiver * (C i - W i t)) * x i t
 + W i t * ν * (target i t - x i t))) t := by
  exact complete_input_derivative drive residue W x target _ hd hr hW hx

/-- SB1 SB4: for arbitrary real q and current/entering useful input J,J₀
and load L,L₀, the signed reserve equals support contribution plus load relief
minus the entering shortfall. No positivity is needed for this identity. It
proves the algebraic decomposition on a common trajectory, not an intervention. -/
theorem break_reserve_decomposition (q J J₀ L L₀ : ℝ) :
    (1 - q) * J - q * L = (1 - q) * (J - J₀) + q * (L₀ - L) - (q * L₀ - (1 - q) * J₀) := by
  ring

/-- The four diagnostic outcomes in SB1; `both` includes joint necessity
and separate sufficiency, distinguished by the theorem below. -/
inductive BreakRoute where
  | load | support | both | none
  deriving DecidableEq

def breakRoute (U L D : ℝ) : BreakRoute :=
  if D < U + L then
    if D < U then (if D < L then .both else .support)
    else (if D < L then .load else .both)
  else .none

/-- SB1 SB4: for arbitrary real support contribution U, load contribution L
and shortfall D, the four named outcomes are exactly the source table's
conditions, including signed deterioration and the two meanings of `both`.
No positivity hypotheses are used. The function has exactly one outcome, so
these equivalences prove disjointness and exhaustiveness of the diagnostic
partition; native realizability of clamped alternatives is not claimed. -/
theorem break_four_way (U L D : ℝ) :
    (breakRoute U L D = .load ↔ D < U + L ∧ D < L ∧ U ≤ D) ∧
    (breakRoute U L D = .support ↔ D < U + L ∧ D < U ∧ L ≤ D) ∧
    (breakRoute U L D = .both ↔ D < U + L ∧ ((U ≤ D ∧ L ≤ D) ∨ (D < U ∧ D < L))) ∧
    (breakRoute U L D = .none ↔ U + L ≤ D) := by
  unfold breakRoute
  split_ifs <;> simp_all

/-- SB1 SB7: for a nonnegative initial shortfall D, positive gain rate and
gain amplitude A strictly above D, at any real time t the exponential gain
exceeds D exactly after the printed logarithmic clock. This proves the
strict-return clock for a supplied exponential profile, not that II produces it. -/
theorem exponential_gain_clock {A D rate t : ℝ} (hD : 0 ≤ D)
    (hA : D < A) (hr : 0 < rate) :
    D < A * (1 - Real.exp (-rate * t)) ↔ Real.log (A / (A - D)) / rate < t := by
  have ha : 0 < A := lt_of_le_of_lt hD hA
  have hc := fading_load_clock (t := t) ha (sub_pos.mpr hA) hr
  constructor
  · intro h
    exact hc.mp (by nlinarith)
  · intro h
    have hh := hc.mpr h
    nlinarith

/-- SB1 SB7: for any nonnegative gain amplitude A no greater than shortfall
D, any real rate and time, exponential gain cannot strictly overcome D.
This is the unavailable-return branch for the supplied profile; it does not
rule out other support or load trajectories. -/
theorem exponential_gain_no_return {A D rate t : ℝ} (hA : 0 ≤ A) (hD : A ≤ D) :
    A * (1 - Real.exp (-rate * t)) ≤ D := by
  nlinarith [mul_nonneg hA (Real.exp_pos (-rate * t)).le]

/-- SB1 SB6: on a nonnegative horizon H, differentiable total gain starting
at zero, derivative between positive low and high throughout [0,H], and a
supplied equality gain(H)=D imply D/high ≤ H ≤ D/low. These are the scalar
rate brackets for either isolated route or their sum; first-root existence,
strict-return infima and mode jumps are not asserted here. -/
theorem break_gain_bracket {H D low high : ℝ} (hH : 0 ≤ H) (hl : 0 < low) (hu : 0 < high)
    (gain rate : ℝ → ℝ) (h0 : gain 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 H, HasDerivAt gain (rate t) t)
    (hb : ∀ t ∈ Set.Icc 0 H, low ≤ rate t ∧ rate t ≤ high)
    (heq : gain H = D) : D / high ≤ H ∧ H ≤ D / low := by
  have h := reserve_zero_bracket hH hl hu (fun t ↦ D - gain t) (fun t ↦ -rate t)
    (fun t ht ↦ (hd t ht).const_sub D)
    (fun t ht ↦ ⟨neg_le_neg (hb t ht).2, neg_le_neg (hb t ht).1⟩)
    (by simp [heq])
  simpa [h0] using h

end
end MindFormal
