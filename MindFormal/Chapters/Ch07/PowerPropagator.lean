import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
12.28's evaluated propagator (RC8.3): for a linear equation y'=K(w)y whose generator is an
everywhere convergent power series Σ_mK_mw^m of bounded linear maps, the coefficients
V_0=Id, (k+1)V_{k+1}=Σ_{m≤k}K_mV_{k-m} give a power series V(w)=Σ_kV_kw^k converging at every w,
V solves V(w)=Id+∫_0^wK(s)V(s)ds, and every solution of the equation is y(w)=V(w)y(0). The bound
on the coefficients is a running maximum: once k+1 ≥ RΣ_m‖K_m‖R^m the recursion cannot raise
max_j‖V_j‖R^j. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- 12.28 (RC8.3): the propagator's coefficients from the generator's coefficients K_m: V_0=Id,
V_{k+1}=(k+1)⁻¹Σ_{m≤k}K_mV_{k-m}. -/
def propCoeff (Kc : ℕ → 𝔸) : ℕ → 𝔸
  | 0 => 1
  | k + 1 => ((k : ℝ) + 1)⁻¹ • ∑ m ∈ range (k + 1), Kc m * propCoeff Kc (k - m)
decreasing_by all_goals omega

theorem propCoeff_zero (Kc : ℕ → 𝔸) : propCoeff Kc 0 = 1 := by
  rw [propCoeff]

/-- 12.28 (RC8.3): (k+1)V_{k+1}=Σ_{m≤k}K_mV_{k-m}. -/
theorem propCoeff_succ (Kc : ℕ → 𝔸) (k : ℕ) :
    ((k : ℝ) + 1) • propCoeff Kc (k + 1) = ∑ m ∈ range (k + 1), Kc m * propCoeff Kc (k - m) := by
  rw [propCoeff, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- 12.28 (RC8.3): if Σ_m‖K_m‖R^m converges, ‖V_k‖R^k is bounded in k. -/
theorem propCoeff_bound (Kc : ℕ → 𝔸) {R : ℝ} (hR : 0 ≤ R)
    (hK : Summable fun m ↦ ‖Kc m‖ * R ^ m) :
    ∃ M, ∀ k, ‖propCoeff Kc k‖ * R ^ k ≤ M := by
  set κ := ∑' m, ‖Kc m‖ * R ^ m with hκ
  have hterm : ∀ m, 0 ≤ ‖Kc m‖ * R ^ m := fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR m)
  obtain ⟨k0, hk0⟩ := exists_nat_ge (R * κ)
  set M := (range (k0 + 1)).sup' nonempty_range_add_one
    (fun j ↦ ‖propCoeff Kc j‖ * R ^ j) with hM
  have hM0 : 0 ≤ M := (mul_nonneg (norm_nonneg _) (pow_nonneg hR 0)).trans
    (Finset.le_sup' (fun j ↦ ‖propCoeff Kc j‖ * R ^ j) (mem_range.mpr (Nat.succ_pos k0)))
  refine ⟨M, fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases le_or_gt k k0 with hk | hk
    · exact Finset.le_sup' (fun j ↦ ‖propCoeff Kc j‖ * R ^ j) (mem_range.mpr (by omega))
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hpos : (0 : ℝ) < (k' : ℝ) + 1 := by positivity
      have hnorm : ‖propCoeff Kc (k' + 1)‖ ≤
          ((k' : ℝ) + 1)⁻¹ * ∑ m ∈ range (k' + 1), ‖Kc m‖ * ‖propCoeff Kc (k' - m)‖ := by
        rw [propCoeff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
        apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hpos).le
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ norm_mul_le _ _)
      have hsplit : (∑ m ∈ range (k' + 1), ‖Kc m‖ * ‖propCoeff Kc (k' - m)‖) * R ^ (k' + 1) =
          R * ∑ m ∈ range (k' + 1), (‖Kc m‖ * R ^ m) *
            (‖propCoeff Kc (k' - m)‖ * R ^ (k' - m)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≤ k' := Nat.lt_succ_iff.mp (mem_range.mp hm)
        have : R ^ (k' + 1) = R * (R ^ m * R ^ (k' - m)) := by
          rw [← pow_add, Nat.add_sub_cancel' hmk, pow_succ]; ring
        rw [this]; ring
      have hle : ∑ m ∈ range (k' + 1), (‖Kc m‖ * R ^ m) *
          (‖propCoeff Kc (k' - m)‖ * R ^ (k' - m)) ≤ κ * M := by
        calc ∑ m ∈ range (k' + 1), (‖Kc m‖ * R ^ m) * (‖propCoeff Kc (k' - m)‖ * R ^ (k' - m))
            ≤ ∑ m ∈ range (k' + 1), (‖Kc m‖ * R ^ m) * M :=
              Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (ih (k' - m) (by omega))
                (hterm m)
          _ = (∑ m ∈ range (k' + 1), ‖Kc m‖ * R ^ m) * M := by rw [Finset.sum_mul]
          _ ≤ κ * M := mul_le_mul_of_nonneg_right
              (hK.sum_le_tsum _ fun m _ ↦ hterm m) hM0
      have hk' : R * κ ≤ (k' : ℝ) + 1 := by
        have : (k0 : ℝ) ≤ k' := by exact_mod_cast (show k0 ≤ k' by omega)
        linarith
      calc ‖propCoeff Kc (k' + 1)‖ * R ^ (k' + 1)
          ≤ ((k' : ℝ) + 1)⁻¹ * (∑ m ∈ range (k' + 1), ‖Kc m‖ * ‖propCoeff Kc (k' - m)‖) *
              R ^ (k' + 1) := mul_le_mul_of_nonneg_right hnorm (pow_nonneg hR _)
        _ = ((k' : ℝ) + 1)⁻¹ * R * ∑ m ∈ range (k' + 1), (‖Kc m‖ * R ^ m) *
              (‖propCoeff Kc (k' - m)‖ * R ^ (k' - m)) := by rw [mul_assoc, hsplit]; ring
        _ ≤ ((k' : ℝ) + 1)⁻¹ * R * (κ * M) :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg (inv_pos.mpr hpos).le hR)
        _ = ((k' : ℝ) + 1)⁻¹ * (R * κ) * M := by ring
        _ ≤ ((k' : ℝ) + 1)⁻¹ * ((k' : ℝ) + 1) * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (inv_pos.mpr hpos).le) hM0
        _ = M := by rw [inv_mul_cancel₀ hpos.ne', one_mul]

/-- 12.28 (RC8.3): a generator series converging at every radius gives a propagator series
converging absolutely at every L. -/
theorem propCoeff_summable (Kc : ℕ → 𝔸) (hK : ∀ R, 0 ≤ R → Summable fun m ↦ ‖Kc m‖ * R ^ m)
    (L : ℝ) : Summable fun k ↦ ‖propCoeff Kc k‖ * |L| ^ k := by
  set R := 2 * |L| + 1 with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨M, hM⟩ := propCoeff_bound Kc hR0.le (hK R hR0.le)
  have hq : |L| / R < 1 := by rw [div_lt_one hR0]; linarith [abs_nonneg L]
  have hq0 : 0 ≤ |L| / R := div_nonneg (abs_nonneg L) hR0.le
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg L) k))
    (fun k ↦ ?_) ((summable_geometric_of_lt_one hq0 hq).mul_left M)
  have hRk : 0 < R ^ k := pow_pos hR0 k
  have := hM k
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ hRk]
  calc ‖propCoeff Kc k‖ * |L| ^ k * R ^ k = (‖propCoeff Kc k‖ * R ^ k) * |L| ^ k := by ring
    _ ≤ M * |L| ^ k := mul_le_mul_of_nonneg_right this (pow_nonneg (abs_nonneg L) k)

/-- 12.28 (RC8.3): the generator K(s)=Σ_ms^mK_m. -/
def powerSeriesFun (Kc : ℕ → 𝔸) (s : ℝ) : 𝔸 := ∑' m, s ^ m • Kc m

/-- 12.28 (RC8.3): a series Σ_m s^m c_m with Σ‖c_m‖R^m convergent for every R converges absolutely
at s, its norm at most Σ‖c_m‖|s|^m. -/
theorem powerSeries_summable {c : ℕ → 𝔸} (hc : ∀ R, 0 ≤ R → Summable fun m ↦ ‖c m‖ * R ^ m)
    (s : ℝ) : Summable fun m ↦ ‖s ^ m • c m‖ := by
  refine (hc |s| (abs_nonneg s)).congr fun m ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]

/-- 12.28 (RC8.3): the product of the generator and the propagator series at s is the series of
s^n(n+1)V_{n+1}. -/
theorem gen_mul_prop [CompleteSpace 𝔸] (Kc : ℕ → 𝔸)
    (hK : ∀ R, 0 ≤ R → Summable fun m ↦ ‖Kc m‖ * R ^ m)
    (s : ℝ) :
    HasSum (fun n : ℕ ↦ s ^ n • (((n : ℝ) + 1) • propCoeff Kc (n + 1)))
      (powerSeriesFun Kc s * powerSeriesFun (propCoeff Kc) s) := by
  have hV : ∀ R, 0 ≤ R → Summable fun m ↦ ‖propCoeff Kc m‖ * R ^ m := fun R hR ↦ by
    have := propCoeff_summable Kc hK R
    rwa [abs_of_nonneg hR] at this
  have h := hasSum_sum_range_mul_of_summable_norm (powerSeries_summable hK s)
    (powerSeries_summable hV s)
  unfold powerSeriesFun
  convert h using 1
  funext n
  rw [propCoeff_succ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_cancel' hmn]

/-- 12.28 (RC8.3): V(w)=Id+∫_0^wK(s)V(s)ds for w ≥ 0. -/
theorem prop_integral [CompleteSpace 𝔸] (Kc : ℕ → 𝔸)
    (hK : ∀ R, 0 ≤ R → Summable fun m ↦ ‖Kc m‖ * R ^ m)
    {w : ℝ} (hw : 0 ≤ w) :
    powerSeriesFun (propCoeff Kc) w =
      1 + ∫ s in (0:ℝ)..w, powerSeriesFun Kc s * powerSeriesFun (propCoeff Kc) s := by
  set c : ℕ → 𝔸 := fun n ↦ ((n : ℝ) + 1) • propCoeff Kc (n + 1) with hcdef
  have hV : ∀ R, 0 ≤ R → Summable fun m ↦ ‖propCoeff Kc m‖ * R ^ m := fun R hR ↦ by
    have := propCoeff_summable Kc hK R
    rwa [abs_of_nonneg hR] at this
  -- the bound: ‖c n‖w^n ≤ the norm of the Cauchy product's n-th term at w
  have hcb : Summable fun n ↦ ‖c n‖ * w ^ n := by
    have h := summable_norm_sum_mul_range_of_summable_norm (powerSeries_summable hK w)
      (powerSeries_summable hV w)
    refine h.congr fun n ↦ ?_
    have : ∑ k ∈ range (n + 1), (w ^ k • Kc k) * (w ^ (n - k) • propCoeff Kc (n - k)) =
        w ^ n • c n := by
      rw [hcdef]
      dsimp only
      rw [propCoeff_succ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
      rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_cancel' hmn]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hw n), mul_comm]
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := w) (F := fun (n : ℕ) (s : ℝ) ↦ s ^ n • c n)
    (f := fun s ↦ powerSeriesFun Kc s * powerSeriesFun (propCoeff Kc) s)
    (fun n _ ↦ ‖c n‖ * w ^ n)
    (fun n ↦ (by fun_prop : Continuous fun s : ℝ ↦ s ^ n • c n).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · have hint : ∀ n : ℕ, ∫ s in (0:ℝ)..w, s ^ n • c n = w ^ (n + 1) • propCoeff Kc (n + 1) := by
      intro n
      rw [intervalIntegral.integral_smul_const, integral_pow, hcdef, smul_smul]
      congr 1
      field_simp
      ring
    simp only [hint] at key
    have hsV := (powerSeries_summable hV w).of_norm
    rw [powerSeriesFun, hsV.tsum_eq_zero_add, ← key.tsum_eq, pow_zero, one_smul, propCoeff_zero]
  · intro n
    filter_upwards with s hs
    rw [uIoc_of_le hw] at hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le n), mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2 n) (norm_nonneg _)
  · filter_upwards with s _
    exact hcb
  · exact intervalIntegrable_const
  · filter_upwards with s _
    exact gen_mul_prop Kc hK s

/-- 12.28 (RC8.3): a power series with coefficients summable at every radius is continuous. -/
theorem powerSeriesFun_continuous [CompleteSpace 𝔸] {c : ℕ → 𝔸}
    (hc : ∀ R, 0 ≤ R → Summable fun m ↦ ‖c m‖ * R ^ m) :
    Continuous (powerSeriesFun c) := by
  rw [continuous_iff_continuousAt]
  intro s0
  set R := |s0| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hon : ContinuousOn (powerSeriesFun c) (Icc (-R) R) := by
    apply continuousOn_tsum (u := fun m ↦ ‖c m‖ * R ^ m) (fun m ↦ by fun_prop) (hc R hR0)
    intro m s hs
    rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) m)
      (norm_nonneg _)
  exact hon.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le s0]) (by linarith [le_abs_self s0]))

/-- 12.28 (RC8.3): the norm of the generator at s is at most Σ_m‖K_m‖|s|^m. -/
theorem powerSeriesFun_norm_le [CompleteSpace 𝔸] {c : ℕ → 𝔸}
    (hc : ∀ R, 0 ≤ R → Summable fun m ↦ ‖c m‖ * R ^ m)
    (s : ℝ) : ‖powerSeriesFun c s‖ ≤ ∑' m, ‖c m‖ * |s| ^ m := by
  refine (norm_tsum_le_tsum_norm (powerSeries_summable hc s)).trans (le_of_eq ?_)
  congr 1
  funext m
  rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]

end Algebra

/-- 12.28 (RC8.3): a continuous φ ≥ 0 on [0,L] with φ(w) ≤ κ∫_0^wφ there is zero there. -/
theorem integral_gronwall_zero {φ : ℝ → ℝ} {κ L : ℝ}
    (hφ : ContinuousOn φ (Icc 0 L)) (h0 : ∀ w ∈ Icc 0 L, 0 ≤ φ w)
    (hle : ∀ w ∈ Icc 0 L, φ w ≤ κ * ∫ s in (0:ℝ)..w, φ s) : ∀ w ∈ Icc 0 L, φ w = 0 := by
  intro w hw
  set ψ : ℝ → ℝ := fun t ↦ ∫ s in (0:ℝ)..t, φ s with hψ
  have hint : ∀ t ∈ Icc 0 L, IntervalIntegrable φ volume 0 t := fun t ht ↦
    (hφ.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
  have hψ0 : ∀ t ∈ Icc 0 L, 0 ≤ ψ t := fun t ht ↦
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦ h0 s ⟨hs.1, hs.2.trans ht.2⟩
  -- e^{-κt}ψ(t) is antitone on [0,L]
  set G : ℝ → ℝ := fun t ↦ Real.exp (-κ * t) * ψ t with hG
  have hψc : ContinuousOn ψ (Icc 0 L) := by
    have hL : 0 ≤ L := hw.1.trans hw.2
    have := intervalIntegral.continuousOn_primitive_interval (μ := (volume : Measure ℝ)) (f := φ)
      (a := 0) (b := L) (by rw [uIcc_of_le hL]; exact hφ.integrableOn_Icc)
    rwa [uIcc_of_le hL] at this
  have hGc : ContinuousOn G (Icc 0 L) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hψc
  have hderiv : ∀ t ∈ interior (Icc 0 L), HasDerivWithinAt G
      (Real.exp (-κ * t) * (φ t - κ * ψ t)) (interior (Icc 0 L)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hφt : ContinuousAt φ t := hφ.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hd1 : HasDerivAt ψ (φ t) t := by
      have h := intervalIntegral.integral_hasDerivAt_right (hint t ⟨ht.1.le, ht.2.le⟩)
        ((hφ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hφt
      exact h
    have hd2 : HasDerivAt (fun t ↦ Real.exp (-κ * t)) (Real.exp (-κ * t) * (-κ)) t := by
      have := ((hasDerivAt_id t).const_mul (-κ)).exp
      simpa [mul_comm] using this
    have := hd2.mul hd1
    apply HasDerivAt.hasDerivWithinAt
    convert this using 1
    ring
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 L) hGc hderiv (by
    intro t ht
    rw [interior_Icc] at ht
    have := hle t ⟨ht.1.le, ht.2.le⟩
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by simp only [hψ]; linarith))
  have hG0 : G 0 = 0 := by simp [hG, hψ]
  have hGw : G w ≤ 0 := by
    have := hanti ⟨le_rfl, hw.1.trans hw.2⟩ hw hw.1
    rwa [hG0] at this
  have hψw : ψ w = 0 := by
    have hpos := Real.exp_pos (-κ * w)
    have : ψ w ≤ 0 := by
      by_contra hc; push Not at hc
      have := mul_pos hpos hc
      simp only [hG] at hGw; linarith
    exact le_antisymm this (hψ0 w hw)
  have := hle w hw
  simp only [hψ] at hψw
  rw [hψw, mul_zero] at this
  exact le_antisymm this (h0 w hw)

section Vectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- 12.28 (RC8.3): every continuous solution of y(w)=y(0)+∫_0^wK(s)y(s)ds on [0,L], K the generator
series, is y(w)=V(w)y(0) there: the evaluated propagator is the solution operator. -/
theorem prop_solution (Kc : ℕ → E →L[ℝ] E)
    (hK : ∀ R, 0 ≤ R → Summable fun m ↦ ‖Kc m‖ * R ^ m) {L : ℝ} (y : ℝ → E)
    (hy : ContinuousOn y (Icc 0 L))
    (heq : ∀ w ∈ Icc 0 L, y w = y 0 + ∫ s in (0:ℝ)..w, powerSeriesFun Kc s (y s)) :
    ∀ w ∈ Icc 0 L, y w = powerSeriesFun (propCoeff Kc) w (y 0) := by
  have hV : ∀ R, 0 ≤ R → Summable fun m ↦ ‖propCoeff Kc m‖ * R ^ m := fun R hR ↦ by
    have := propCoeff_summable Kc hK R
    rwa [abs_of_nonneg hR] at this
  have hKc := powerSeriesFun_continuous hK
  have hVc := powerSeriesFun_continuous hV
  set z : ℝ → E := fun w ↦ y w - powerSeriesFun (propCoeff Kc) w (y 0) with hz
  have hzc : ContinuousOn z (Icc 0 L) :=
    hy.sub ((hVc.clm_apply continuous_const).continuousOn)
  have hKyc : ∀ t ∈ Icc 0 L, IntervalIntegrable (fun s ↦ powerSeriesFun Kc s (y s)) volume 0 t := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (hKc.continuousOn.clm_apply (hy.mono (Icc_subset_Icc le_rfl ht.2)))
  have hKVc : ∀ t, IntervalIntegrable (fun s ↦ powerSeriesFun Kc s
      (powerSeriesFun (propCoeff Kc) s (y 0))) volume 0 t := fun t ↦
    (hKc.clm_apply (hVc.clm_apply continuous_const)).intervalIntegrable _ _
  have hzeq : ∀ w ∈ Icc 0 L, z w = ∫ s in (0:ℝ)..w, powerSeriesFun Kc s (z s) := by
    intro w hw
    have hVw := prop_integral Kc hK hw.1
    have hap : powerSeriesFun (propCoeff Kc) w (y 0) =
        y 0 + ∫ s in (0:ℝ)..w, powerSeriesFun Kc s (powerSeriesFun (propCoeff Kc) s (y 0)) := by
      rw [hVw, add_apply, one_apply_eq_self]
      congr 1
      have hint : IntervalIntegrable (fun s ↦ powerSeriesFun Kc s * powerSeriesFun (propCoeff Kc) s)
          volume 0 w := (hKc.mul hVc).intervalIntegrable _ _
      rw [ContinuousLinearMap.intervalIntegral_apply hint]
      rfl
    simp only [hz]
    rw [heq w hw, hap]
    rw [show ∀ a b c : E, a + b - (a + c) = b - c from fun a b c ↦ by abel,
      ← intervalIntegral.integral_sub (hKyc w hw) (hKVc w)]
    congr 1
    funext s
    rw [map_sub]
  -- Grönwall on ‖z‖
  set κ := ∑' m, ‖Kc m‖ * |L| ^ m with hκ
  have hκ0 : 0 ≤ κ := tsum_nonneg fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg L) m)
  have hKbound : ∀ s ∈ Icc 0 L, ‖powerSeriesFun Kc s‖ ≤ κ := by
    intro s hs
    refine (powerSeriesFun_norm_le hK s).trans ?_
    have hs' : Summable fun m ↦ ‖Kc m‖ * |s| ^ m := by
      rw [abs_of_nonneg hs.1]; exact hK s hs.1
    refine hs'.tsum_le_tsum (fun m ↦ ?_) (hK |L| (abs_nonneg L))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s)
      (by rw [abs_of_nonneg hs.1, abs_of_nonneg (hs.1.trans hs.2)]; exact hs.2) m) (norm_nonneg _)
  have hφ := integral_gronwall_zero (φ := fun w ↦ ‖z w‖) (κ := κ) hzc.norm (fun w _ ↦ norm_nonneg _)
    (by
      intro w hw
      rw [hzeq w hw]
      have hzi : IntervalIntegrable (fun s ↦ ‖z s‖) volume 0 w :=
        (hzc.norm.mono (by rw [uIcc_of_le hw.1]; exact Icc_subset_Icc le_rfl hw.2)
          ).intervalIntegrable
      calc ‖∫ s in (0:ℝ)..w, powerSeriesFun Kc s (z s)‖
          ≤ ∫ s in (0:ℝ)..w, ‖powerSeriesFun Kc s (z s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hw.1
        _ ≤ ∫ s in (0:ℝ)..w, κ * ‖z s‖ := by
            apply intervalIntegral.integral_mono_on hw.1
            · exact (((hKc.continuousOn.clm_apply hzc).mono (Icc_subset_Icc le_rfl hw.2)).norm
                ).intervalIntegrable_of_Icc hw.1
            · exact hzi.const_mul κ
            · intro s hs
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hKbound s ⟨hs.1, hs.2.trans hw.2⟩) (norm_nonneg _))
        _ = κ * ∫ s in (0:ℝ)..w, ‖z s‖ := intervalIntegral.integral_const_mul _ _)
  intro w hw
  have := hφ w hw
  rw [norm_eq_zero] at this
  simp only [hz] at this
  exact sub_eq_zero.mp this

end Vectors

/-! ### The recursion expanded into the composition sum (RC8.3) -/

section Composition

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- 12.28 (RC8.3): the term of a composition p (latest block first, p_0 the last part):
K_{p_0}K_{p_1}⋯K_{p_{j-1}} over Π_h(Σ_{k≥h}p_k+(j-h)), the book's Π_h(p_1+⋯+p_h+h) read from the
other end. -/
def compTerm (Kc : ℕ → 𝔸) {j : ℕ} (p : Fin j → ℕ) : 𝔸 :=
  ((∏ h : Fin j,
    (((∑ k ∈ Finset.univ.filter (fun k : Fin j ↦ h ≤ k), p k) + (j - h : ℕ) : ℕ) : ℝ))⁻¹) •
    (List.ofFn fun h ↦ Kc (p h)).prod

theorem compTerm_cons (Kc : ℕ → 𝔸) {j : ℕ} (m : ℕ) (r : Fin j → ℕ) :
    compTerm Kc (Fin.cons m r : Fin (j + 1) → ℕ) =
      (((m + ∑ k, r k + (j + 1) : ℕ) : ℝ))⁻¹ • (Kc m * compTerm Kc r) := by
  unfold compTerm
  rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have h0 : (∑ k ∈ Finset.univ.filter (fun k : Fin (j + 1) ↦ (0 : Fin (j + 1)) ≤ k),
      (Fin.cons m r : Fin (j + 1) → ℕ) k) = m + ∑ k, r k := by
    rw [Finset.filter_true_of_mem (fun k _ ↦ Fin.zero_le k), Fin.sum_univ_succ]
    simp
  have hs : ∀ h : Fin j, (∑ k ∈ Finset.univ.filter (fun k : Fin (j + 1) ↦ h.succ ≤ k),
      (Fin.cons m r : Fin (j + 1) → ℕ) k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin j ↦ h ≤ k), r k := by
    intro h
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_le_succ_iff]
    simp
  rw [h0]
  simp only [hs, Fin.val_zero, Nat.sub_zero, Fin.val_succ]
  have hj : ∀ h : Fin j, j + 1 - (h.1 + 1) = j - h.1 := fun h ↦ by omega
  simp only [hj]
  rw [mul_smul_comm, smul_smul, mul_inv]

omit [NormedAlgebra ℝ 𝔸] in
theorem sum_antidiagonalTuple_succ {j : ℕ} (n : ℕ) (f : (Fin (j + 1) → ℕ) → 𝔸) :
    ∑ p ∈ Finset.Nat.antidiagonalTuple (j + 1) n, f p =
      ∑ mn ∈ antidiagonal n, ∑ r ∈ Finset.Nat.antidiagonalTuple j mn.2,
        f (Fin.cons mn.1 r) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ ↦ ⟨(p 0, n - p 0), Fin.tail p⟩)
    (fun q _ ↦ Fin.cons q.1.1 q.2) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.Nat.mem_antidiagonalTuple.mp hp
    rw [Fin.sum_univ_succ] at hp'
    refine Finset.mem_sigma.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_,
      Finset.Nat.mem_antidiagonalTuple.mpr ?_⟩
    · change p 0 + (n - p 0) = n
      omega
    · change ∑ i, Fin.tail p i = n - p 0
      simp only [Fin.tail]
      omega
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hq
    have h1' := Finset.HasAntidiagonal.mem_antidiagonal.mp h1
    have h2' := Finset.Nat.mem_antidiagonalTuple.mp h2
    apply Finset.Nat.mem_antidiagonalTuple.mpr
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  · intro p _
    simp
  · intro q hq
    obtain ⟨h1, -⟩ := Finset.mem_sigma.mp hq
    have h1' := Finset.HasAntidiagonal.mem_antidiagonal.mp h1
    obtain ⟨⟨m, n'⟩, r⟩ := q
    simp only at h1'
    simp only [Fin.cons_zero, Fin.tail_cons]
    congr 1
    ext <;> simp
    omega
  · intro p _
    simp

omit [NormedAlgebra ℝ 𝔸] in
theorem triangle_swap (f : ℕ → ℕ → 𝔸) (K : ℕ) :
    ∑ j ∈ range (K + 1), ∑ m ∈ range (K - j + 1), f j m =
      ∑ m ∈ range (K + 1), ∑ j ∈ range (K - m + 1), f j m := by
  have hrange : ∀ a, a ≤ K → range (K - a + 1) = (range (K + 1)).filter (fun b ↦ a + b ≤ K) := by
    intro a ha
    ext b
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  calc ∑ j ∈ range (K + 1), ∑ m ∈ range (K - j + 1), f j m
      = ∑ j ∈ range (K + 1), ∑ m ∈ range (K + 1), if j + m ≤ K then f j m else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hrange j (by simp at hj; omega), Finset.sum_filter]
    _ = ∑ m ∈ range (K + 1), ∑ j ∈ range (K + 1), if j + m ≤ K then f j m else 0 :=
        Finset.sum_comm
    _ = ∑ m ∈ range (K + 1), ∑ j ∈ range (K - m + 1), f j m := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [hrange m (by simp at hm; omega), Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]

/-- 12.28 (RC8.3): the recursion expanded: V_K is the finite composition sum over j parts p (Σp=K-j)
of K_{p_0}⋯K_{p_{j-1}}/Π_h(Σ_{k≥h}p_k+(j-h)). -/
theorem propCoeff_eq_compSum (Kc : ℕ → 𝔸) (K : ℕ) :
    propCoeff Kc K = ∑ j ∈ range (K + 1),
      ∑ p ∈ Finset.Nat.antidiagonalTuple j (K - j), compTerm Kc p := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    rcases K with _ | K
    · simp [propCoeff_zero, compTerm, Finset.Nat.antidiagonalTuple_zero_zero]
    · -- peel j = 0, which is empty, and the first part of every other composition
      rw [Finset.sum_range_succ', Nat.sub_zero, Finset.Nat.antidiagonalTuple_zero_succ,
        Finset.sum_empty, add_zero]
      have hstep : ∀ j ∈ range (K + 1),
          ∑ p ∈ Finset.Nat.antidiagonalTuple (j + 1) (K + 1 - (j + 1)),
          compTerm Kc p = ((K : ℝ) + 1)⁻¹ • ∑ m ∈ range (K - j + 1),
            Kc m * ∑ r ∈ Finset.Nat.antidiagonalTuple j (K - j - m), compTerm Kc r := by
        intro j hj
        have hjK : j ≤ K := by simp at hj; omega
        rw [show K + 1 - (j + 1) = K - j by omega, sum_antidiagonalTuple_succ,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m n' ↦
            ∑ r ∈ Finset.Nat.antidiagonalTuple j n', compTerm Kc (Fin.cons m r : Fin (j + 1) → ℕ)),
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [compTerm_cons]
        have hr' := (Finset.Nat.mem_antidiagonalTuple.mp hr)
        have hm' : m ≤ K - j := by simp at hm; omega
        have : m + ∑ k, r k + (j + 1) = K + 1 := by omega
        rw [this]
        push_cast
        rfl
      rw [Finset.sum_congr rfl hstep, ← Finset.smul_sum]
      rw [propCoeff]
      congr 1
      rw [triangle_swap (fun j m ↦ Kc m * ∑ r ∈ Finset.Nat.antidiagonalTuple j (K - j - m),
        compTerm Kc r) K]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmK : m ≤ K := by simp at hm; omega
      rw [ih (K - m) (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show K - j - m = K - m - j by omega]

end Composition

end
end MindFormal
