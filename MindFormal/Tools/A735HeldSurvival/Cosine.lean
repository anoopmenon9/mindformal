import MindFormal.Tools.BrownianAbsorption.Series
set_option linter.style.header false

/-! G21, the derivative of the odd-cosine survival series at every positive
spectral parameter, with its continuity. Pure analysis. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set Filter Topology
open MindFormal.BrownianAbsorption
open scoped BigOperators

/-- The `m`-th term of the derivative of `survivalSeries`. -/
def oddTerm (a : ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (-(2 * (m : ℝ) + 1) * Real.exp (-((2 * (m : ℝ) + 1) ^ 2) * a))

/-- The termwise derivative of `survivalSeries`. -/
def survivalDeriv (a : ℝ) : ℝ := (4 / Real.pi) * ∑' m : ℕ, oddTerm a m

theorem odd_bound_summable {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Summable (fun m : ℕ ↦ (2 * (m : ℝ) + 1) * q ^ m) := by
  have h0 : Summable (fun m : ℕ ↦ (m : ℝ) ^ 1 * q ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_nonneg hq0])
  have h1 := h0.mul_left 2
  have h2 := summable_geometric_of_lt_one hq0 hq
  refine (h1.add h2).congr fun m ↦ ?_
  simp only [pow_one]
  ring

theorem deriv_term_bound {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (m : ℕ) :
    ‖oddTerm y m‖ ≤ (2 * (m : ℝ) + 1) * Real.exp (-a) ^ m := by
  rw [oddTerm, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
    abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1),
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hm : (m : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  nlinarith [mul_le_mul hm hy ha.le (by positivity), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- `survivalSeries` is differentiable at every positive spectral parameter. -/
theorem survivalSeries_hasDerivAt {a : ℝ} (ha : 0 < a) :
    HasDerivAt survivalSeries (survivalDeriv a) a := by
  have hq0 : 0 ≤ Real.exp (-(a / 2)) := (Real.exp_pos _).le
  have hq : Real.exp (-(a / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := hasDerivAt_tsum_of_isPreconnected
    (g := fun (m : ℕ) (y : ℝ) ↦ (-1 : ℝ) ^ m * magnitude y m)
    (g' := fun (m : ℕ) (y : ℝ) ↦ oddTerm y m)
    (u := fun m : ℕ ↦ (2 * (m : ℝ) + 1) * Real.exp (-(a / 2)) ^ m) (t := Ioi (a / 2)) (y₀ := a)
    (odd_bound_summable hq0 hq) isOpen_Ioi (isPreconnected_Ioi)
    (fun (m : ℕ) y _ ↦ by
      have hm : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have h := ((((hasDerivAt_id y).const_mul (-((2 * (m : ℝ) + 1) ^ 2))).exp).div_const
        (2 * (m : ℝ) + 1)).const_mul ((-1 : ℝ) ^ m)
      convert h using 1
      · funext z
        simp only [magnitude, id_eq]
      · simp only [oddTerm, id_eq]
        field_simp)
    (fun (m : ℕ) y hy ↦ deriv_term_bound (by linarith) (le_of_lt hy) m)
    (show a ∈ Ioi (a / 2) by simp only [mem_Ioi]; linarith)
    (by
      have h := summable_survival ha
      exact h)
    (show a ∈ Ioi (a / 2) by simp only [mem_Ioi]; linarith)
  have he : survivalSeries = fun y ↦ (4 / Real.pi) * ∑' m : ℕ, (-1 : ℝ) ^ m * magnitude y m := by
    funext y
    rfl
  rw [he, survivalDeriv]
  exact hs.const_mul _

theorem survivalDeriv_continuousOn : ContinuousOn survivalDeriv (Ioi 0) := by
  intro a ha
  have ha' : (0 : ℝ) < a := ha
  have hq0 : 0 ≤ Real.exp (-(a / 2)) := (Real.exp_pos _).le
  have hq : Real.exp (-(a / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc : ContinuousOn (fun y ↦ ∑' m : ℕ, oddTerm y m) (Ici (a / 2)) :=
    continuousOn_tsum (u := fun m : ℕ ↦ (2 * (m : ℝ) + 1) * Real.exp (-(a / 2)) ^ m)
      (fun (m : ℕ) ↦ (by unfold oddTerm; fun_prop :
        Continuous fun y : ℝ ↦ oddTerm y m).continuousOn)
      (odd_bound_summable hq0 hq)
      (fun (m : ℕ) y (hy : a / 2 ≤ y) ↦ deriv_term_bound (by linarith) hy m)
  have hat : ContinuousAt (fun y ↦ ∑' m : ℕ, oddTerm y m) a :=
    hc.continuousAt (Ici_mem_nhds (by linarith))
  exact (hat.const_mul (4 / Real.pi)).continuousWithinAt

end
end MindFormal.A735HeldSurvival
