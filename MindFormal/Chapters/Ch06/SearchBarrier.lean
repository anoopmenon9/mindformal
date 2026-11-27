import MindFormal.Chapters.Ch06.BreakReach
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Filter Topology

/-- SI1 SI2: for positive ν and horizon H, positive entering shortfall d,
and target allowance ε satisfying ε(exp(νH)-1)<d, the displayed remaining
activity gap is positive. ε need not be nonnegative for this algebraic result.
This proves the finite-horizon gap calculation, not the target enclosure. -/
theorem barrier_gap_pos {ν H d ε : ℝ} (_hν : 0 < ν) (_hH : 0 < H)
    (_hd : 0 < d) (hε : ε * (Real.exp (ν * H) - 1) < d) :
    0 < d * Real.exp (-ν * H) - ε * (1 - Real.exp (-ν * H)) := by
  have he : 0 < Real.exp (ν * H) := Real.exp_pos _
  have hid : d * Real.exp (-ν * H) - ε * (1 - Real.exp (-ν * H)) =
      (d - ε * (Real.exp (ν * H) - 1)) / Real.exp (ν * H) := by
    rw [show - ν * H = -(ν * H) by ring, Real.exp_neg]
    field_simp
  rw [hid]
  exact div_pos (sub_pos.mpr hε) he

/-- SI1 SI2, MM1 MM3: positive activity rate ν, horizon H and unscaled
loading bound G give a strictly positive integrating-factor variance with G
squared retained. This proves only the variance constant's sign. -/
theorem integrating_variance_pos {ν H G : ℝ} (hν : 0 < ν) (hH : 0 < H) (hG : 0 < G) :
    0 < G ^ 2 * (Real.exp (2 * ν * H) - 1) / (2 * ν) := by
  apply div_pos _ (by positivity)
  apply mul_pos (sq_pos_of_pos hG)
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))

/-- SI1 SI2, MM1 MM3: for arbitrary real noise scale χ, loading G, rate ν
and horizon H, factoring the squared loading separates χ² from the unscaled
variance. This algebra has no sign assumptions; it does not identify a process
quadratic variation without its loading hypothesis. -/
theorem integrating_variance_scale (χ G ν H : ℝ) :
    (χ * G) ^ 2 * (Real.exp (2 * ν * H) - 1) / (2 * ν) =
      χ ^ 2 * (G ^ 2 * (Real.exp (2 * ν * H) - 1) / (2 * ν)) := by
  ring

/-- SI1 SI2: for a nonempty finite index set s, positive activity exponent
A and positive coordinate exponents b i for every i in s, their finite
minimum with A is positive and is at most A and each b i. This is the exact
minimum-constant algebra; the passage and enclosure estimates are external. -/
theorem barrier_minimum {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (A : ℝ) (b : I → ℝ) (hA : 0 < A) (hb : ∀ i ∈ s, 0 < b i) :
    0 < min A (s.inf' hs b) ∧ min A (s.inf' hs b) ≤ A ∧
      ∀ i ∈ s, min A (s.inf' hs b) ≤ b i := by
  refine ⟨lt_min hA ((Finset.lt_inf'_iff hs).mpr hb), min_le_left _ _, ?_⟩
  intro i hi
  exact (min_le_right _ _).trans (Finset.inf'_le b hi)

/-- SI1 SI2: for a finite coordinate type, positive χ, any real p bounded
by the activity exponential plus the sum of coordinate exponentials, and a
common exponent K no greater than any of their exponents, p is bounded by
2(card I+1)exp(-K/χ²). No independence or sign of p or K is assumed. This
proves aggregation of supplied bounds, not the stochastic estimates themselves. -/
theorem exponential_union_bound {I : Type*} [Fintype I]
    {p A K χ : ℝ} (b : I → ℝ) (hχ : 0 < χ) (hA : K ≤ A) (hb : ∀ i, K ≤ b i)
    (hp : p ≤ 2 * Real.exp (-A / χ ^ 2) + 2 * ∑ i, Real.exp (-b i / χ ^ 2)) :
    p ≤ 2 * ((Fintype.card I : ℝ) + 1) * Real.exp (-K / χ ^ 2) := by
  have hden : 0 < χ ^ 2 := sq_pos_of_pos hχ
  have he : Real.exp (-A / χ ^ 2) ≤ Real.exp (-K / χ ^ 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hA) hden.le)
  have hs : (∑ i, Real.exp (-b i / χ ^ 2)) ≤ (Fintype.card I : ℝ) * Real.exp (-K / χ ^ 2) := by
    calc
      _ ≤ ∑ _i : I, Real.exp (-K / χ ^ 2) := Finset.sum_le_sum fun i _ ↦
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hb i)) hden.le)
      _ = _ := by simp
  nlinarith

/-- SI1 SI3: for positive K, coefficient C at least one, tolerance ε
strictly between zero and one, and positive χ smaller than sqrt(K/log(C/ε)),
the supplied bound p ≤ C exp(-K/χ²) implies p<ε. It also proves the threshold
is positive. This is the epsilon-delta algebra; obtaining K and the probability
bound requires SI2's complete enclosure and scalar passage certificate. -/
theorem noise_threshold {p K C ε χ : ℝ} (hK : 0 < K) (hC : 1 ≤ C)
    (he : 0 < ε) (he1 : ε < 1) (hχ : 0 < χ)
    (hsmall : χ < Real.sqrt (K / Real.log (C / ε)))
    (hp : p ≤ C * Real.exp (-K / χ ^ 2)) :
    0 < Real.sqrt (K / Real.log (C / ε)) ∧ p < ε := by
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hl : 0 < Real.log (C / ε) := Real.log_pos ((one_lt_div he).mpr (he1.trans_le hC))
  have hratio : 0 < K / Real.log (C / ε) := div_pos hK hl
  have hs := Real.sq_sqrt hratio.le
  have hsq : χ ^ 2 < K / Real.log (C / ε) := by
    nlinarith [Real.sqrt_nonneg (K / Real.log (C / ε))]
  have hm : χ ^ 2 * Real.log (C / ε) < K := (lt_div_iff₀ hl).mp hsq
  have hlog : Real.log (C / ε) < K / χ ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hχ)).mpr (by nlinarith)
  have hexp := Real.exp_lt_exp.mpr (neg_lt_neg hlog)
  have hid : Real.exp (-Real.log (C / ε)) = ε / C := by
    rw [Real.exp_neg, Real.exp_log (div_pos hc he), inv_div]
  rw [hid, ← neg_div] at hexp
  refine ⟨Real.sqrt_pos.mpr hratio, hp.trans_lt ?_⟩
  have hh := mul_lt_mul_of_pos_left hexp hc
  have hid2 : C * (ε / C) = ε := by field_simp
  rwa [hid2] at hh

/-- SI1 SI7: for positive χ and positive prefactor c and arbitrary real
barrier A, the logarithm of the displayed cχ exp(A/χ²) comparison, scaled by
χ², equals A plus the two prefactor corrections. This is the exact algebra
of the proposed asymptotic expression; it does not identify the reflected mean. -/
theorem mean_proxy_log {χ c A : ℝ} (hχ : 0 < χ) (hc : 0 < c) :
    χ ^ 2 * Real.log (c * χ * Real.exp (A / χ ^ 2)) =
      A + χ ^ 2 * Real.log c + χ ^ 2 * Real.log χ := by
  rw [Real.log_mul (mul_pos hc hχ).ne' (Real.exp_pos _).ne',
    Real.log_mul hc.ne' hχ.ne', Real.log_exp]
  field_simp
  ring

/-- SI1 SI7: for positive constant prefactor c and arbitrary real barrier A,
the explicit cχ exp(A/χ²) expression has scaled-log limit A as positive χ
tends to zero. Substituting A=ν(need-target)² covers both printed prefactors.
This proves the reference expression's exponent, not the unformalized Laplace
asymptotic or stopped-Ito identification of that expression with the mean. -/
theorem mean_proxy_exponent {c : ℝ} (hc : 0 < c) (A : ℝ) :
    Tendsto (fun χ : ℝ ↦ χ ^ 2 * Real.log (c * χ * Real.exp (A / χ ^ 2))) (𝓝[>] 0) (𝓝 A) := by
  have hz : Tendsto (fun χ : ℝ ↦ χ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun χ : ℝ ↦ χ ^ 2 * Real.log χ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.rpow_two, mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero (r := 2) (by norm_num))
  have hsum := ((tendsto_const_nhds (x := A)).add ((hz.pow 2).mul_const (Real.log c))).add hlog
  have hsum' : Tendsto (fun χ : ℝ ↦ A + χ ^ 2 * Real.log c + χ ^ 2 * Real.log χ)
      (𝓝[>] 0) (𝓝 A) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [self_mem_nhdsWithin] with χ hχ
  exact (mean_proxy_log hχ hc).symm

end
end MindFormal
