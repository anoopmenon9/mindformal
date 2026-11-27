import MindFormal.Tools.A735HeldSurvival.Series
set_option linter.style.header false

/-! G21, RT1.6's `𝒰_χ` as an evaluated entire function: termwise
derivatives, `C²` regularity, the reflecting equation
`(ς²/2)𝒰'' + ν(T - x)𝒰' = χ𝒰`, `𝒰(0) = 1`, `𝒰'(0) = 0`, and continuity in the
Laplace parameter with `𝒰 = 1` at parameter zero. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set Filter Topology Metric
open scoped BigOperators ContDiff

variable {c : ℕ → ℝ}

theorem EntireBound.deriv_bound (h : EntireBound c) (R : ℝ) (hR : 1 ≤ R) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n (y : ℝ), y ∈ ball (0 : ℝ) R →
      ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ u n := by
  obtain ⟨u, hu, hb⟩ := h.weighted 1 R
  refine ⟨u, hu, fun n y hy ↦ ?_⟩
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hy' : |y| ^ (n - 1) ≤ R ^ n :=
    (pow_le_pow_left₀ (abs_nonneg y) hy.le (n - 1)).trans
      (pow_le_pow_right₀ hR (Nat.sub_le n 1))
  have hbn := hb n
  rw [pow_one, abs_of_nonneg hR0] at hbn
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  calc |c n| * ((n : ℝ) * |y| ^ (n - 1)) ≤ |c n| * ((n : ℝ) * R ^ n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg n))
          (abs_nonneg _)
    _ = (n : ℝ) * |c n| * R ^ n := by ring
    _ ≤ u n := hbn

/-- Termwise differentiation of an entire power series, at every point. -/
theorem EntireBound.hasDerivAt (h : EntireBound c) (x : ℝ) :
    HasDerivAt (powerSum c) (powerSum (shiftDeriv c) x) x := by
  let R : ℝ := |x| + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg x]
  obtain ⟨u, hu, hb⟩ := h.deriv_bound R hR
  have hball : x ∈ ball (0 : ℝ) R := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
    dsimp [R]
    linarith
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n y ↦ c n * y ^ n)
    (g' := fun n y ↦ c n * ((n : ℝ) * y ^ (n - 1))) hu isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (c n)) hb
    (mem_ball_self (zero_lt_one.trans_le hR)) (h.summable 0) hball
  have hs : Summable (fun n ↦ c n * ((n : ℝ) * x ^ (n - 1))) :=
    Summable.of_norm_bounded hu fun n ↦ hb n x hball
  have he : (∑' n, c n * ((n : ℝ) * x ^ (n - 1))) = powerSum (shiftDeriv c) x := by
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, powerSum, shiftDeriv,
      Nat.cast_succ, Nat.add_sub_cancel]
    congr 1
    funext n
    ring
  rw [← he]
  exact hd

theorem EntireBound.differentiable (h : EntireBound c) : Differentiable ℝ (powerSum c) :=
  fun x ↦ (h.hasDerivAt x).differentiableAt

theorem EntireBound.deriv_eq (h : EntireBound c) :
    deriv (powerSum c) = powerSum (shiftDeriv c) :=
  funext fun x ↦ (h.hasDerivAt x).deriv

theorem EntireBound.contDiff_two (h : EntireBound c) : ContDiff ℝ 2 (powerSum c) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨h.differentiable, by simp, ?_⟩
  rw [h.deriv_eq, contDiff_one_iff_deriv, h.shift.deriv_eq]
  exact ⟨h.shift.differentiable, h.shift.shift.differentiable.continuous⟩

theorem powerSum_zero (c : ℕ → ℝ) : powerSum c 0 = c 0 := by
  unfold powerSum
  rw [tsum_eq_single 0 (fun n hn ↦ by rw [zero_pow hn, mul_zero])]
  simp

/-- RT1.6's entire function `𝒰_χ(x)` for activity amplitude `ς`. -/
def passageU (ν T ς χ x : ℝ) : ℝ := powerSum (passageCoeff ν T (ς ^ 2 / 2) χ) x

variable {ν T ς χ : ℝ}

theorem passageU_entire (hν : 0 ≤ ν) (hς : ς ≠ 0) :
    EntireBound (passageCoeff ν T (ς ^ 2 / 2) χ) :=
  passageCoeff_entire hν (by positivity)

theorem passageU_at_zero : passageU ν T ς χ 0 = 1 := by
  rw [passageU, powerSum_zero, passageCoeff_zero]

theorem passageU_contDiff (hν : 0 ≤ ν) (hς : ς ≠ 0) : ContDiff ℝ 2 (passageU ν T ς χ) :=
  (passageU_entire hν hς).contDiff_two

theorem passageU_deriv (hν : 0 ≤ ν) (hς : ς ≠ 0) :
    deriv (passageU ν T ς χ) = powerSum (shiftDeriv (passageCoeff ν T (ς ^ 2 / 2) χ)) :=
  (passageU_entire hν hς).deriv_eq

theorem passageU_second (hν : 0 ≤ ν) (hς : ς ≠ 0) :
    deriv (deriv (passageU ν T ς χ)) =
      powerSum (shiftDeriv (shiftDeriv (passageCoeff ν T (ς ^ 2 / 2) χ))) := by
  rw [passageU_deriv hν hς, (passageU_entire hν hς).shift.deriv_eq]

/-- The reflecting derivative vanishes at the origin. -/
theorem passageU_deriv_zero (hν : 0 ≤ ν) (hς : ς ≠ 0) : deriv (passageU ν T ς χ) 0 = 0 := by
  rw [passageU_deriv hν hς, powerSum_zero, shiftDeriv, zero_add, passageCoeff_one, mul_zero]

/-- The coefficient form of RT1.6's equation for any positive half-variance `a`. -/
theorem powerSum_equation {a : ℝ} (hν : 0 ≤ ν) (ha : 0 < a) (x : ℝ) :
    a * powerSum (shiftDeriv (shiftDeriv (passageCoeff ν T a χ))) x +
      ν * (T - x) * powerSum (shiftDeriv (passageCoeff ν T a χ)) x =
        χ * powerSum (passageCoeff ν T a χ) x := by
  have h := passageCoeff_entire (T := T) (χ := χ) hν ha
  have h1 := h.shift
  have h2 := h1.shift
  have e1 := ((h2.summable x).hasSum).mul_left a
  have e2 := ((h1.summable x).hasSum).mul_left (ν * T)
  have e4 := ((h.summable x).hasSum).mul_left χ
  have e3 : HasSum (fun n : ℕ ↦ ν * ((n : ℝ) * passageCoeff ν T a χ n * x ^ n))
      (ν * (x * powerSum (shiftDeriv (passageCoeff ν T a χ)) x)) := by
    apply HasSum.mul_left
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    have hh := ((h1.summable x).hasSum).mul_left x
    convert hh using 1
    · funext n
      simp only [shiftDeriv, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    · rfl
  have hz := (e1.add e2).sub (e3.add e4)
  have hzero : (fun n : ℕ ↦ a * (shiftDeriv (shiftDeriv (passageCoeff ν T a χ)) n * x ^ n) +
      ν * T * (shiftDeriv (passageCoeff ν T a χ) n * x ^ n) -
        (ν * ((n : ℝ) * passageCoeff ν T a χ n * x ^ n) +
          χ * (passageCoeff ν T a χ n * x ^ n))) = fun _ ↦ 0 := by
    funext n
    have hr := passageCoeff_recursion (ν := ν) (T := T) (χ := χ) ha.ne' n
    simp only [shiftDeriv]
    push_cast
    linear_combination x ^ n * hr
  rw [hzero] at hz
  have := hz.unique hasSum_zero
  unfold powerSum at this ⊢
  linarith

/-- RT1.6's equation: `(ς²/2)𝒰'' + ν(T - x)𝒰' = χ𝒰` at every point. -/
theorem passageU_equation (hν : 0 ≤ ν) (hς : ς ≠ 0) (x : ℝ) :
    ς ^ 2 / 2 * deriv (deriv (passageU ν T ς χ)) x +
      ν * (T - x) * deriv (passageU ν T ς χ) x = χ * passageU ν T ς χ x := by
  rw [passageU_second hν hς, passageU_deriv hν hς]
  exact powerSum_equation hν (by positivity) x

/-- Coefficients at a parameter of modulus at most `X` are dominated by the
nonnegative coefficients with parameter `X` and target `-|T|`. -/
theorem passageCoeff_abs_le {a X : ℝ} (hν : 0 ≤ ν) (ha : 0 < a) (hX : |χ| ≤ X) (n : ℕ) :
    |passageCoeff ν T a χ n| ≤ passageCoeff ν (-|T|) a X n ∧
      0 ≤ passageCoeff ν (-|T|) a X n := by
  have hX0 : 0 ≤ X := (abs_nonneg χ).trans hX
  have hp : ∀ j, (|passageCoeff ν T a χ j| ≤ passageCoeff ν (-|T|) a X j ∧
      0 ≤ passageCoeff ν (-|T|) a X j) ∧
      (|passageCoeff ν T a χ (j + 1)| ≤ passageCoeff ν (-|T|) a X (j + 1) ∧
        0 ≤ passageCoeff ν (-|T|) a X (j + 1)) := by
    intro j
    induction j with
    | zero =>
      simp only [zero_add, passageCoeff_zero, passageCoeff_one, abs_one, abs_zero, le_refl,
        zero_le_one, and_self]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hden : 0 < a * (((j : ℝ) + 2) * ((j : ℝ) + 1)) := by positivity
      change |passageCoeff ν T a χ (j + 2)| ≤ passageCoeff ν (-|T|) a X (j + 2) ∧
        0 ≤ passageCoeff ν (-|T|) a X (j + 2)
      rw [passageCoeff_succ_succ, passageCoeff_succ_succ, abs_div, abs_of_pos hden]
      have hq0 := ih.1.2
      have hq1 := ih.2.2
      have hnum : 0 ≤ (X + ν * j) * passageCoeff ν (-|T|) a X j -
          ν * -|T| * (j + 1) * passageCoeff ν (-|T|) a X (j + 1) := by
        have : 0 ≤ (X + ν * j) * passageCoeff ν (-|T|) a X j := by positivity
        have : 0 ≤ ν * |T| * (j + 1) * passageCoeff ν (-|T|) a X (j + 1) := by positivity
        linarith
      refine ⟨div_le_div_of_nonneg_right ?_ hden.le, div_nonneg hnum hden.le⟩
      have hχj : |χ + ν * j| ≤ X + ν * j := by
        calc |χ + ν * j| ≤ |χ| + |ν * j| := abs_add_le _ _
          _ = |χ| + ν * j := by rw [abs_of_nonneg (mul_nonneg hν hj)]
          _ ≤ X + ν * j := by linarith
      calc _ ≤ |(χ + ν * j) * passageCoeff ν T a χ j| +
            |ν * T * (j + 1) * passageCoeff ν T a χ (j + 1)| := abs_sub _ _
        _ = |χ + ν * j| * |passageCoeff ν T a χ j| +
            ν * |T| * ((j : ℝ) + 1) * |passageCoeff ν T a χ (j + 1)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hν,
            abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
        _ ≤ (X + ν * j) * passageCoeff ν (-|T|) a X j +
            ν * |T| * ((j : ℝ) + 1) * passageCoeff ν (-|T|) a X (j + 1) := by
          apply add_le_add
          · exact mul_le_mul hχj ih.1.1 (abs_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_left ih.2.1 (by positivity)
        _ = _ := by ring
  exact (hp n).1

theorem passagePair_continuous {a : ℝ} (n : ℕ) :
    Continuous (fun χ ↦ passagePair ν T a χ n) := by
  induction n with
  | zero => exact continuous_const
  | succ j ih =>
    change Continuous (fun χ ↦ ((passagePair ν T a χ j).2,
      ((χ + ν * j) * (passagePair ν T a χ j).1 -
        ν * T * (j + 1) * (passagePair ν T a χ j).2) / (a * ((j + 2) * (j + 1)))))
    exact ih.snd.prodMk ((((continuous_id.add continuous_const).mul ih.fst).sub
      (continuous_const.mul ih.snd)).div_const _)

theorem passageCoeff_param_zero {a : ℝ} (n : ℕ) : passageCoeff ν T a 0 (n + 1) = 0 := by
  have hp : ∀ j, passagePair ν T a 0 (j + 1) = (0, 0) := by
    intro j
    induction j with
    | zero =>
      change ((passagePair ν T a 0 0).2, ((0 + ν * ((0 : ℕ) : ℝ)) * (passagePair ν T a 0 0).1 -
        ν * T * (((0 : ℕ) : ℝ) + 1) * (passagePair ν T a 0 0).2) /
          (a * ((((0 : ℕ) : ℝ) + 2) * (((0 : ℕ) : ℝ) + 1)))) = (0, 0)
      simp [passagePair]
    | succ j ih =>
      change ((passagePair ν T a 0 (j + 1)).2,
        ((0 + ν * ((j + 1 : ℕ) : ℝ)) * (passagePair ν T a 0 (j + 1)).1 -
          ν * T * (((j + 1 : ℕ) : ℝ) + 1) * (passagePair ν T a 0 (j + 1)).2) /
            (a * ((((j + 1 : ℕ) : ℝ) + 2) * (((j + 1 : ℕ) : ℝ) + 1)))) = (0, 0)
      rw [ih]
      simp
  rw [passageCoeff, hp n]

theorem passageU_param_zero (x : ℝ) : passageU ν T ς 0 x = 1 := by
  unfold passageU powerSum
  rw [tsum_eq_single 0 (fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [passageCoeff_param_zero, zero_mul])]
  simp [passageCoeff_zero]

/-- `𝒰_χ(x) → 1` as the Laplace parameter decreases to zero. -/
theorem passageU_tendsto_one (hν : 0 ≤ ν) (hς : ς ≠ 0) (x : ℝ) :
    Tendsto (fun χ ↦ passageU ν T ς χ x) (𝓝 0) (𝓝 1) := by
  set a : ℝ := ς ^ 2 / 2
  have ha : 0 < a := by positivity
  obtain ⟨u, hu, hb⟩ := (passageCoeff_entire (T := -|T|) (χ := 1) hν ha).weighted 0 x
  have hc : ContinuousOn (fun χ ↦ passageU ν T ς χ x) (Icc (-1) 1) := by
    apply continuousOn_tsum (u := u) (f := fun n χ ↦ passageCoeff ν T a χ n * x ^ n)
      (fun n ↦ (((passagePair_continuous (ν := ν) (T := T) (a := a) n).fst).mul
        continuous_const).continuousOn) hu
    intro n χ hχ
    have hχ1 : |χ| ≤ 1 := abs_le.mpr hχ
    have hcn := passageCoeff_abs_le (T := T) hν ha hχ1 n
    have hbn := hb n
    rw [pow_zero, one_mul] at hbn
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |passageCoeff ν T a χ n| * |x| ^ n ≤
          |passageCoeff ν (-|T|) a 1 n| * |x| ^ n := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [abs_of_nonneg hcn.2]
          exact hcn.1
      _ ≤ u n := hbn
  have hat : ContinuousAt (fun χ ↦ passageU ν T ς χ x) 0 :=
    hc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  simpa only [passageU_param_zero] using hat.tendsto

end
end MindFormal.A735HeldSurvival
