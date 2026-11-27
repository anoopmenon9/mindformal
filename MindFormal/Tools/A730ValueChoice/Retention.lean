import Mathlib
set_option linter.style.header false

/-! The equal-exposure activity carrier, the retained scores, the shared-pool
response solution and the continuous first-crossing transfer of 16.13 §§4–6
and (AO8). Real analysis only; no mind object. -/
namespace MindFormal.A730ValueChoice
noncomputable section
open Set Real intervalIntegral MeasureTheory

/-! ### Equation I at a held target: the carrier -/

/-- Equation I's relaxation at a constant target, from entering activity `x₀`. -/
def relax (ν T x₀ t : ℝ) : ℝ := T + (x₀ - T) * exp (-ν * t)

theorem relax_hasDerivAt (ν T x₀ t : ℝ) :
    HasDerivAt (relax ν T x₀) (ν * (T - relax ν T x₀ t)) t := by
  have h := (((hasDerivAt_id t).const_mul (-ν)).exp.const_mul (x₀ - T)).const_add T
  rw [show ν * (T - relax ν T x₀ t) = (x₀ - T) * (exp (-ν * id t) * (-ν * 1)) by
    simp only [relax, id]; ring]
  exact h

theorem relax_zero (ν T x₀ : ℝ) : relax ν T x₀ 0 = x₀ := by simp [relax]

/-- The relaxation is the only solution of `x' = ν(T − x)` on `[a, b]` through
its value at `a`. -/
theorem relax_unique {ν T a b : ℝ} {y : ℝ → ℝ}
    (hc : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt y (ν * (T - y t)) (Ici t) t) :
    ∀ t ∈ Icc a b, y t = relax ν T (y a) (t - a) := by
  let z : ℝ → ℝ := fun t ↦ (y t - T) * exp (ν * t)
  have hz : ∀ t ∈ Ico a b, HasDerivWithinAt z 0 (Ici t) t := by
    intro t ht
    have he : HasDerivAt (fun s ↦ exp (ν * s)) (exp (ν * t) * ν) t := by
      simpa using ((hasDerivAt_id t).const_mul ν).exp
    have h1 : HasDerivWithinAt z (ν * (T - y t) * exp (ν * t) + (y t - T) * (exp (ν * t) * ν))
        (Ici t) t := ((hd t ht).sub_const T).mul he.hasDerivWithinAt
    convert h1 using 1
    ring
  have hzc : ContinuousOn z (Icc a b) :=
    (hc.sub continuousOn_const).mul (by fun_prop)
  have hconst := constant_of_has_deriv_right_zero hzc hz
  intro t ht
  have h := hconst t ht
  simp only [z] at h
  have he : exp (ν * t) ≠ 0 := (exp_pos _).ne'
  have e : y t - T = (y a - T) * exp (ν * a) / exp (ν * t) := by
    rw [eq_div_iff he, h]
  simp only [relax]
  rw [show y t = T + (y t - T) by ring, e, mul_div_assoc, ← exp_sub]
  congr 2
  ring_nf

/-- (AO8)'s two equal exposures of duration `d`, rate `ν`, from zero entering
activity: a code described first ends at `χ w ϑ d_ret`, one described second at
`χ w ϑ`, with `d_ret = e^{−νd}` and `ϑ = 1 − d_ret`. -/
theorem two_readings (ν d χ w : ℝ) :
    relax ν 0 (relax ν (χ * w) 0 d) d = χ * w * (1 - exp (-ν * d)) * exp (-ν * d) ∧
      relax ν (χ * w) (relax ν 0 0 d) d = χ * w * (1 - exp (-ν * d)) := by
  simp only [relax]
  constructor <;> ring

/-- The common money-to-response rule `G(m)/(χϑ)` summed over an option's own
codes gives the retained score `d_μ S_μ`, `S_μ = Σ w_c G_c`. -/
theorem retained_score {ι : Type*} (s : Finset ι) (χ ϑ dμ : ℝ) (w G : ι → ℝ)
    (hχ : χ ≠ 0) (hϑ : ϑ ≠ 0) :
    ∑ c ∈ s, G c / (χ * ϑ) * (χ * w c * ϑ * dμ) = dμ * ∑ c ∈ s, w c * G c := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  field_simp

/-- For positive scores and `0 < d ≤ 1`, a winner survives both reading orders
exactly when it survives being read first. -/
theorem both_orders {SW SL d : ℝ} (hL : 0 < SL) (hd : 0 < d) (hd1 : d ≤ 1) :
    (SL < d * SW ∧ d * SL < SW) ↔ SL < d * SW := by
  constructor
  · exact fun h ↦ h.1
  · intro h
    refine ⟨h, ?_⟩
    have hSW : 0 < SW := by
      by_contra hc
      push Not at hc
      nlinarith
    calc d * SL ≤ SL := by nlinarith
      _ < d * SW := h
      _ ≤ SW := by nlinarith

/-! ### The shared-pool response -/

/-- An offered output's response target: support `1 + J e^{−t}` in the pool
`3 + J_Σ e^{−t}`, at threshold `g`. -/
def respTarget (J Js g t : ℝ) : ℝ := (1 + J * exp (-t)) / (3 + Js * exp (-t)) - g

/-- Equation I's reference response from zero entering activity at `ν = 1`. -/
def respRef (J Js g t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, exp (-(t - s)) * respTarget J Js g s

theorem respTarget_continuous {J Js g : ℝ} (hJs : 0 ≤ Js) : Continuous (respTarget J Js g) := by
  unfold respTarget
  refine Continuous.sub (Continuous.div (by fun_prop) (by fun_prop) fun t ↦ ?_) continuous_const
  have : 0 ≤ Js * exp (-t) := mul_nonneg hJs (exp_pos _).le
  linarith

theorem respRef_eq {J Js g : ℝ} (t : ℝ) :
    respRef J Js g t = exp (-t) * ∫ s in (0 : ℝ)..t, exp s * respTarget J Js g s := by
  rw [respRef, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← exp_add]
  ring_nf

/-- The reference solves Equation I, `x' = T − x`, from zero. -/
theorem respRef_hasDerivAt {J Js g : ℝ} (hJs : 0 ≤ Js) (t : ℝ) :
    HasDerivAt (respRef J Js g) (respTarget J Js g t - respRef J Js g t) t := by
  have hc : Continuous fun s ↦ exp s * respTarget J Js g s :=
    continuous_exp.mul (respTarget_continuous hJs)
  have hI := integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hE := (hasDerivAt_neg t).exp
  have h := hE.mul hI
  have hf : respRef J Js g = fun t ↦ exp (-t) * ∫ s in (0 : ℝ)..t, exp s * respTarget J Js g s :=
    funext respRef_eq
  rw [hf]
  convert h using 1
  beta_reduce
  have : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  linear_combination (-respTarget J Js g t) * this

theorem respRef_zero (J Js g : ℝ) : respRef J Js g 0 = 0 := by simp [respRef]

/-- The two responses differ by `(J_i − J_j) e^{−t} ∫₀ᵗ ds/(3 + J_Σ e^{−s})`. -/
theorem respRef_sub {Ji Jj Js g : ℝ} (hJs : 0 ≤ Js) (t : ℝ) :
    respRef Ji Js g t - respRef Jj Js g t =
      (Ji - Jj) * exp (-t) * ∫ s in (0 : ℝ)..t, 1 / (3 + Js * exp (-s)) := by
  have hti := respTarget_continuous (J := Ji) (g := g) hJs
  have htj := respTarget_continuous (J := Jj) (g := g) hJs
  have hci : Continuous fun s ↦ exp (-(t - s)) * respTarget Ji Js g s := by fun_prop
  have hcj : Continuous fun s ↦ exp (-(t - s)) * respTarget Jj Js g s := by fun_prop
  rw [respRef, respRef, ← intervalIntegral.integral_sub (hci.intervalIntegrable 0 t)
    (hcj.intervalIntegrable 0 t), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hd : 0 < 3 + Js * exp (-s) := by have := mul_nonneg hJs (exp_pos (-s)).le; linarith
  have e : exp (-(t - s)) * exp (-s) = exp (-t) := by rw [← exp_add]; ring_nf
  have hT : respTarget Ji Js g s - respTarget Jj Js g s =
      (Ji - Jj) * exp (-s) / (3 + Js * exp (-s)) := by
    simp only [respTarget]
    field_simp
    ring
  calc exp (-(t - s)) * respTarget Ji Js g s - exp (-(t - s)) * respTarget Jj Js g s
      = exp (-(t - s)) * (respTarget Ji Js g s - respTarget Jj Js g s) := by ring
    _ = (Ji - Jj) * (exp (-(t - s)) * exp (-s)) * (1 / (3 + Js * exp (-s))) := by
        rw [hT]; ring
    _ = (Ji - Jj) * exp (-t) * (1 / (3 + Js * exp (-s))) := by rw [e]

/-- The lower bound `(J_i − J_j) t e^{−t}/5` when the pool is at most five. -/
theorem respRef_lead {Ji Jj Js g t : ℝ} (hJs : 0 ≤ Js) (hJs2 : Js ≤ 2) (hij : Jj ≤ Ji)
    (ht : 0 ≤ t) :
    (Ji - Jj) * t * exp (-t) / 5 ≤ respRef Ji Js g t - respRef Jj Js g t := by
  rw [respRef_sub hJs]
  have hint : t / 5 ≤ ∫ s in (0 : ℝ)..t, 1 / (3 + Js * exp (-s)) := by
    have hc : Continuous fun s : ℝ ↦ 1 / (3 + Js * exp (-s)) :=
      Continuous.div continuous_const (by fun_prop) fun s ↦ by
        have := mul_nonneg hJs (exp_pos (-s)).le; linarith
    have hmono := intervalIntegral.integral_mono_on ht
      (continuous_const.intervalIntegrable (μ := volume) 0 t)
      (hc.intervalIntegrable 0 t) (f := fun _ ↦ (1 : ℝ) / 5) fun s hs ↦ by
        have h1 : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith [hs.1])
        have h2 : 0 < 3 + Js * exp (-s) := by
          have := mul_nonneg hJs (exp_pos (-s)).le; linarith
        exact one_div_le_one_div_of_le h2 (by nlinarith [mul_le_mul_of_nonneg_left h1 hJs])
    simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, mul_comm] using hmono
  have hp : 0 ≤ (Ji - Jj) * exp (-t) := mul_nonneg (by linarith) (exp_pos _).le
  calc (Ji - Jj) * t * exp (-t) / 5 = (Ji - Jj) * exp (-t) * (t / 5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hint hp

end
end MindFormal.A730ValueChoice
