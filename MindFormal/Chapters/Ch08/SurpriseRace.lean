import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
13.15's comparisons as functions (VH2): the onset sign window of a learned cue (the positive root
of e^z=1+χz and its lower Lambert-W branch), the held-read first crossing and its order, the
two-point delivery response and the moment counterexamples. They name no object of the
equations. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set Real
open scoped BigOperators

/-! ### The onset window -/

/-- 13.15 (S3): for χ>1, g(z)=e^z−1−χz has exactly one positive root z* (beyond log χ), is negative
on (0,z*) and positive beyond it: g decreases on [0,log χ] from g(0)=0 and increases after. -/
theorem onset_root {χ : ℝ} (hχ : 1 < χ) :
    ∃ zs, log χ < zs ∧ exp zs = 1 + χ * zs ∧ ∀ z, 0 < z → (exp z < 1 + χ * z ↔ z < zs) := by
  set g := fun z ↦ exp z - 1 - χ * z
  have hχ0 : 0 < χ := by linarith
  have hlog : 0 < log χ := log_pos hχ
  have hgd : ∀ z, HasDerivAt g (exp z - χ) z := fun z ↦ by
    have h2 : HasDerivAt (fun y : ℝ ↦ χ * y) χ z := by
      simpa using (hasDerivAt_id z).const_mul χ
    exact ((hasDerivAt_exp z).sub_const 1).sub h2
  have hgc : Continuous g := by fun_prop
  have hanti : StrictAntiOn g (Icc 0 (log χ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hgc.continuousOn
    intro z hz
    rw [interior_Icc] at hz
    rw [(hgd z).deriv, sub_neg, ← exp_log hχ0]
    exact exp_lt_exp.mpr hz.2
  have hmono : StrictMonoOn g (Ici (log χ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hgc.continuousOn
    intro z hz
    rw [interior_Ici] at hz
    rw [(hgd z).deriv, sub_pos, ← exp_log hχ0]
    exact exp_lt_exp.mpr hz
  have hg0 : g 0 = 0 := by simp [g]
  have hglog : g (log χ) < 0 := by
    have := hanti ⟨le_rfl, hlog.le⟩ ⟨hlog.le, le_rfl⟩ hlog
    rw [hg0] at this; exact this
  have hz2 : log χ ≤ 2 * χ := by
    have := log_le_sub_one_of_pos hχ0; linarith
  have hg2 : 0 < g (2 * χ) := by
    have := quadratic_le_exp_of_nonneg (by linarith : (0:ℝ) ≤ 2 * χ)
    simp only [g]; nlinarith
  obtain ⟨zs, hzs, hgzs⟩ : ∃ zs ∈ Icc (log χ) (2 * χ), g zs = 0 :=
    intermediate_value_Icc hz2 hgc.continuousOn ⟨hglog.le, hg2.le⟩
  have hzslog : log χ < zs := by
    rcases (hzs.1).lt_or_eq with h | h
    · exact h
    · rw [← h] at hgzs; linarith
  refine ⟨zs, hzslog, by simp only [g] at hgzs; linarith, fun z hz ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · by_contra hc
    have hzz : zs ≤ z := not_lt.mp hc
    have : g zs ≤ g z := hmono.monotoneOn hzs.1 (hzs.1.trans hzz) hzz
    simp only [g] at this hgzs; linarith
  · have : g z < 0 := by
      rcases le_or_gt z (log χ) with h' | h'
      · have := hanti ⟨le_rfl, hlog.le⟩ ⟨hz.le, h'⟩ hz
        rwa [hg0] at this
      · have := hmono h'.le hzs.1 h
        rwa [hgzs] at this
    simp only [g] at this; linarith

/-- 13.15 (S3): the positive root z* (beyond log χ) of e^z=1+χz gives w=−z*−1/χ on the lower
Lambert-W branch: w ≤ −1 and we^w=−e^{−1/χ}/χ, so t_turn=z*/ν=(−W₋₁(−e^{−1/χ}/χ)−1/χ)/ν. -/
theorem onset_lambert {χ zs : ℝ} (hχ : 1 < χ) (hzs : log χ < zs) (hroot : exp zs = 1 + χ * zs) :
    -zs - 1 / χ ≤ -1 ∧ (-zs - 1 / χ) * exp (-zs - 1 / χ) = -exp (-1 / χ) / χ := by
  have hχ0 : 0 < χ := by linarith
  constructor
  · have := one_sub_inv_le_log_of_pos hχ0
    rw [one_div]; linarith
  · rw [show -zs - 1 / χ = -1 / χ - zs by ring, exp_sub, hroot]
    have : (0:ℝ) < 1 + χ * zs := by rw [← hroot]; exact exp_pos _
    field_simp
    ring

/-! ### The held-read crossing -/

/-- 13.15 (S4): x(t)=𝒯+(x₀−𝒯)e^{−νt} with x₀<ϑ<𝒯 reaches ϑ first at t=−ν^{−1}log𝒜, 𝒜=(𝒯−ϑ)/(𝒯−x₀),
and stays below it before; with 𝒯 ≤ ϑ (and x₀<ϑ) it never reaches ϑ. -/
theorem held_read_crossing {ν T x0 θ : ℝ} (hν : 0 < ν) (hx0 : x0 < θ) :
    let x := fun t ↦ T + (x0 - T) * exp (-ν * t)
    (θ < T → let A := (T - θ) / (T - x0)
      0 < A ∧ A < 1 ∧ x (-(1 / ν) * log A) = θ ∧ 0 < -(1 / ν) * log A ∧
        ∀ t, 0 ≤ t → t < -(1 / ν) * log A → x t < θ) ∧
    (T ≤ θ → ∀ t, 0 ≤ t → x t < θ) := by
  intro x
  constructor
  · intro hθT A
    have hTx : 0 < T - x0 := by linarith
    have hA0 : 0 < A := div_pos (by linarith) hTx
    have hA1 : A < 1 := by rw [div_lt_one hTx]; linarith
    have hlog : log A < 0 := log_neg hA0 hA1
    refine ⟨hA0, hA1, ?_, by
      have : 0 < 1 / ν := by positivity
      nlinarith, fun t ht htA ↦ ?_⟩
    · simp only [x]
      rw [show -ν * (-(1 / ν) * log A) = log A by field_simp, exp_log hA0]
      simp only [A]
      field_simp
      ring
    · simp only [x]
      have : A < exp (-ν * t) := by
        rw [← exp_log hA0]; apply exp_lt_exp.mpr
        have := mul_lt_mul_of_pos_left htA hν
        rw [show ν * (-(1 / ν) * log A) = -log A by field_simp] at this
        linarith
      have h2 : (T - θ) < (T - x0) * exp (-ν * t) := by
        have := (div_lt_iff₀ hTx).mp (show (T - θ) / (T - x0) < exp (-ν * t) from this)
        linarith
      nlinarith
  · intro hTθ t ht
    simp only [x]
    have he : 0 < exp (-ν * t) := exp_pos _
    have he1 : exp (-ν * t) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
    rcases le_or_gt x0 T with h | h
    · have : (x0 - T) * exp (-ν * t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) he.le
      rcases lt_or_eq_of_le hTθ with h' | h'
      · linarith
      · have : (x0 - T) * exp (-ν * t) < 0 := by
          rcases lt_or_eq_of_le h with h'' | h''
          · exact mul_neg_of_neg_of_pos (by linarith) he
          · rw [h''] at hx0; linarith
        linarith
    · nlinarith

/-- 13.15 (S4): for two crossing candidates, t_i<t_j exactly when 𝒜_i>𝒜_j (𝒜 ∈ (0,1)). -/
theorem crossing_order {ν Ai Aj : ℝ} (hν : 0 < ν) (hi : 0 < Ai) (hj : 0 < Aj) :
    -(1 / ν) * log Ai < -(1 / ν) * log Aj ↔ Aj < Ai := by
  have hν' : 0 < 1 / ν := by positivity
  constructor
  · intro h
    have : log Aj < log Ai := by nlinarith
    exact (log_lt_log_iff hj hi).mp this
  · intro h
    have := (log_lt_log_iff hj hi).mpr h
    nlinarith

/-- 13.15 (S4): from x₀<𝒯, x(t)=𝒯+(x₀−𝒯)e^{−νt} has reached ϑ at t exactly when e^{−νt} ≤ 𝒜. -/
theorem crossing_threshold_iff {ν T x0 θ t : ℝ} (hT : x0 < T) :
    θ ≤ T + (x0 - T) * exp (-ν * t) ↔ exp (-ν * t) ≤ (T - θ) / (T - x0) := by
  have h : 0 < T - x0 := by linarith
  rw [le_div_iff₀ h]
  constructor <;> intro hh <;> nlinarith

/-- 13.15: in the held read with every candidate initially below its activity requirement
(x₀_i<ϑ_i), let i₀ have the largest crossing quantity 𝒜 among those that can cross (ϑ_i<𝒯_i). At
t*=−ν^{−1}log𝒜_{i₀}, a candidate has reached its requirement exactly when it can cross and its 𝒜
equals the maximum, and then exactly at it (its score is ω); before t* none has. -/
theorem first_crossing_winner {m : ℕ} {ν : ℝ} (hν : 0 < ν) (x0 θ T : Fin m → ℝ)
    (hbelow : ∀ i, x0 i < θ i) (i0 : Fin m) (hi0 : θ i0 < T i0)
    (hmax : ∀ i, θ i < T i → (T i - θ i) / (T i - x0 i) ≤ (T i0 - θ i0) / (T i0 - x0 i0)) :
    let x := fun i t ↦ T i + (x0 i - T i) * exp (-ν * t)
    let ts := -(1 / ν) * log ((T i0 - θ i0) / (T i0 - x0 i0))
    0 < ts ∧
    (∀ i, θ i ≤ x i ts ↔ (θ i < T i ∧
      (T i - θ i) / (T i - x0 i) = (T i0 - θ i0) / (T i0 - x0 i0))) ∧
    (∀ i, θ i < T i → (T i - θ i) / (T i - x0 i) = (T i0 - θ i0) / (T i0 - x0 i0) →
      x i ts = θ i) ∧
    (∀ t, 0 ≤ t → t < ts → ∀ i, x i t < θ i) := by
  intro x ts
  have hA0 := (held_read_crossing (T := T i0) hν (hbelow i0)).1 hi0
  obtain ⟨hA0pos, hA0one, -, hts, -⟩ := hA0
  set A0 := (T i0 - θ i0) / (T i0 - x0 i0)
  have hets : exp (-ν * ts) = A0 := by
    simp only [ts]; rw [show -ν * (-(1 / ν) * log A0) = log A0 by field_simp, exp_log hA0pos]
  refine ⟨hts, fun i ↦ ⟨fun h ↦ ?_, fun ⟨hc, heq⟩ ↦ ?_⟩, fun i hc heq ↦ ?_, fun t ht htt i ↦ ?_⟩
  · by_cases hc : θ i < T i
    · have hxT : x0 i < T i := (hbelow i).trans hc
      have := (crossing_threshold_iff (ν := ν) (t := ts) hxT).mp h
      rw [hets] at this
      exact ⟨hc, le_antisymm (hmax i hc) this⟩
    · exact absurd h (not_le.mpr ((held_read_crossing (T := T i) hν (hbelow i)).2
        (not_lt.mp hc) ts hts.le))
  · exact (crossing_threshold_iff ((hbelow i).trans hc)).mpr (by rw [hets, heq])
  · simp only [x]; rw [hets, ← heq]; field_simp [(show T i - x0 i ≠ 0 by linarith [hbelow i])]
    ring
  · by_cases hc : θ i < T i
    · have hxT : x0 i < T i := (hbelow i).trans hc
      by_contra hcon
      have := (crossing_threshold_iff (ν := ν) (t := t) hxT).mp (not_lt.mp hcon)
      have hlt : exp (-ν * ts) < exp (-ν * t) := exp_lt_exp.mpr (by nlinarith)
      rw [hets] at hlt
      linarith [hmax i hc]
    · exact (held_read_crossing (T := T i) hν (hbelow i)).2 (not_lt.mp hc) t ht

/-! ### Moments and the two-point response -/

/-- 13.15 (S5): at ϖ=1/4, R=4, Q=1, the responses z, z³/(1+z²) and max(−1,min(z,1)) have the
two-point expected responses ϖk(R−Q)+(1−ϖ)k(−Q) equal to 0, 3/10 and −1/2; and at the mean
prediction Q=ϖR the expected absolute surprise is 2ϖ(1−ϖ)R. -/
theorem two_point_responses :
    (1/4 : ℝ) * (4 - 1) + (1 - 1/4) * (-1) = 0 ∧
    (1/4 : ℝ) * ((4 - 1) ^ 3 / (1 + (4 - 1) ^ 2)) + (1 - 1/4) * ((-1) ^ 3 / (1 + (-1) ^ 2)) = 3/10 ∧
    (1/4 : ℝ) * max (-1) (min (4 - 1) 1) + (1 - 1/4) * max (-1) (min (-1) 1) = -1/2 ∧
    ∀ ϖ R : ℝ, 0 ≤ ϖ → ϖ ≤ 1 → 0 ≤ R →
      ϖ * |R - ϖ * R| + (1 - ϖ) * |-(ϖ * R)| = 2 * ϖ * (1 - ϖ) * R := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun ϖ R h0 h1 hR ↦ ?_⟩
  rw [show R - ϖ * R = (1 - ϖ) * R by ring, abs_of_nonneg (mul_nonneg (by linarith) hR),
    abs_neg, abs_of_nonneg (mul_nonneg h0 hR)]
  ring

/-- 13.15 (S5): the three responses are nondecreasing, 1- or 2-Lipschitz-free of growth beyond
linear: z³/(1+z²) is nondecreasing with |k(z)| ≤ |z|, and the clip is nondecreasing and 1-Lipschitz
with |k(z)| ≤ |z|. -/
theorem admitted_responses :
    Monotone (fun z : ℝ ↦ z ^ 3 / (1 + z ^ 2)) ∧ (∀ z : ℝ, |z ^ 3 / (1 + z ^ 2)| ≤ |z|) ∧
    Monotone (fun z : ℝ ↦ max (-1) (min z 1)) ∧
    LipschitzWith 1 (fun z : ℝ ↦ max (-1) (min z 1)) ∧
    (∀ z : ℝ, |max (-1) (min z 1)| ≤ |z|) := by
  refine ⟨?_, fun z ↦ ?_, fun a b hab ↦ max_le_max le_rfl (min_le_min hab le_rfl), ?_, fun z ↦ ?_⟩
  · apply monotone_of_deriv_nonneg
      (Differentiable.div (by fun_prop) (by fun_prop) (fun z ↦ by positivity))
    intro z
    have h1 : (0:ℝ) < 1 + z ^ 2 := by positivity
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ 3 / (1 + z ^ 2))
        ((3 * z ^ 2 * (1 + z ^ 2) - z ^ 3 * (2 * z)) / (1 + z ^ 2) ^ 2) z := by
      have := ((hasDerivAt_pow 3 z).div ((hasDerivAt_pow 2 z).const_add 1) h1.ne')
      convert this using 1; simp
    change 0 ≤ deriv (fun z : ℝ ↦ z ^ 3 / (1 + z ^ 2)) z
    rw [hd.deriv]
    apply div_nonneg _ (by positivity)
    nlinarith [sq_nonneg z, sq_nonneg (z ^ 2)]
  · have h1 : (0:ℝ) < 1 + z ^ 2 := by positivity
    rw [abs_div, abs_of_pos h1, div_le_iff₀ h1]
    rw [show |z ^ 3| = |z| * z ^ 2 by rw [pow_succ, abs_mul, abs_pow, sq_abs]; ring]
    nlinarith [abs_nonneg z]
  · exact (LipschitzWith.id.min_const 1).const_max (-1)
  · rcases le_or_gt z (-1) with h | h
    · rw [min_eq_left (by linarith), max_eq_left h]; rw [abs_of_neg (by linarith : z < 0)]
      norm_num; linarith
    · rcases le_or_gt z 1 with h' | h'
      · rw [min_eq_left h', max_eq_right h.le]
      · rw [min_eq_right h'.le, max_eq_right (by norm_num)]
        rw [abs_of_pos (by linarith : (0:ℝ) < z)]; norm_num; linarith

/-- 13.15: mean and variance do not identify the expected bounded magnitude drive E|v|/(1+|v|): ±1
with chances 1/2 (mean 0, variance 1) gives 1/2; ±20 with chances 1/800 each and 0 otherwise (mean
0, variance 1) gives 1/420; ±20 with chances 1/400 each (mean 0, variance 2) gives 1/210, so more
variance does not order it either. -/
theorem moment_counterexamples :
    ((1/2 : ℝ) * 1 + 1/2 * (-1) = 0 ∧ (1/2 : ℝ) * 1 ^ 2 + 1/2 * (-1) ^ 2 = 1 ∧
      (1/2 : ℝ) * (1 / (1 + 1)) + 1/2 * (1 / (1 + 1)) = 1/2) ∧
    ((1/800 : ℝ) * 20 + 1/800 * (-20) + 399/400 * 0 = 0 ∧
      (1/800 : ℝ) * 20 ^ 2 + 1/800 * (-20) ^ 2 + 399/400 * 0 ^ 2 = 1 ∧
      (1/800 : ℝ) * (20 / (1 + 20)) + 1/800 * (20 / (1 + 20)) + 399/400 * 0 = 1/420) ∧
    ((1/400 : ℝ) * 20 + 1/400 * (-20) + 398/400 * 0 = 0 ∧
      (1/400 : ℝ) * 20 ^ 2 + 1/400 * (-20) ^ 2 + 398/400 * 0 ^ 2 = 2 ∧
      (1/400 : ℝ) * (20 / (1 + 20)) + 1/400 * (20 / (1 + 20)) + 398/400 * 0 = 1/210) := by
  norm_num

end
end MindFormal
