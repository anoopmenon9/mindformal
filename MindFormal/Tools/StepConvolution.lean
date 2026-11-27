import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

/-! PG1.7: the integrated error of a finite step display and the D4 contraction.
The jump at the initial presentation is included, from the zero prehistory. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- PG1.7: the exponential filter from zero contracts the integral of absolute
differences. The only hypotheses are a positive rate, nonnegative horizon and
integrability of the two signals on that horizon. -/
theorem expConv_integral_abs_sub {ν H : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 H)
    (hg : IntervalIntegrable g volume 0 H) :
    (∫ t in (0 : ℝ)..H, |expConv ν 0 f t - expConv ν 0 g t|) ≤
      ∫ t in (0 : ℝ)..H, |f t - g t| := by
  let q := expConv ν 0 (fun t ↦ |f t - g t|)
  have hi := (hf.sub hg).abs
  have hq := expConv_integral (ν := ν) (x₀ := 0) hH hi
  have hqi : IntervalIntegrable q volume 0 H := hq.1.continuousOn.intervalIntegrable
  have hnn : 0 ≤ q H := by
    dsimp [q, expConv]
    have : 0 ≤ ∫ t in (0 : ℝ)..H, Real.exp (ν * t) * |f t - g t| :=
      intervalIntegral.integral_nonneg hH
      (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg (f t - g t)))
    positivity
  have heq := hq.2 0 H le_rfl hH le_rfl
  rw [expConv_zero, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi hqi] at heq
  have hbound : (∫ t in (0 : ℝ)..H, q t) ≤ ∫ t in (0 : ℝ)..H, |f t - g t| := by
    nlinarith
  apply le_trans (b := ∫ t in (0 : ℝ)..H, q t) _ hbound
  apply intervalIntegral.integral_mono_on hH
  · exact ((expConv_integral (ν := ν) (x₀ := 0) hH hf).1.continuousOn.sub
      (expConv_integral (ν := ν) (x₀ := 0) hH hg).1.continuousOn).abs.intervalIntegrable
  · exact hqi
  · intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 H := by
      rw [uIcc_of_le ht.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl ht.2
    have hb := expConv_sub_le (x₀ := 0) (xb₀ := 0) hν ht.1 (hf.mono_set hsub) (hg.mono_set hsub)
      (d₀ := 0) (by simp)
    simpa only [q, expConv_eq, mul_zero, zero_add] using hb

/-- A finite display's single jump, with its value at the switching instant
taken on the preceding side. This endpoint convention does not affect integrals. -/
def stepJump (a v t : ℝ) : ℝ := if a < t then v else 0

/-- A jump signal is integrable on every finite interval; no time regularity
of the actual world's returned stream is required by this comparison signal. -/
theorem stepJump_integrable (a v b c : ℝ) :
    IntervalIntegrable (stepJump a v) volume b c := by
  change IntervalIntegrable ((Ioi a).indicator (fun _ : ℝ ↦ v)) volume b c
  have h : IntervalIntegrable (fun _ : ℝ ↦ v) volume b c := intervalIntegrable_const
  exact ⟨h.1.indicator measurableSet_Ioi, h.2.indicator measurableSet_Ioi⟩

/-- Multiplication by one bounded step preserves integrability on a finite
interval. Only the factor's integrability is assumed. -/
theorem stepJump_mul_integrable {a t v : ℝ}
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 t) :
    IntervalIntegrable (fun w ↦ f w * stepJump a v w) volume 0 t := by
  have hh := hf.mul_const v
  have hhh : IntervalIntegrable ((Ioi a).indicator (fun w ↦ f w * v)) volume 0 t :=
    ⟨hh.1.indicator measurableSet_Ioi, hh.2.indicator measurableSet_Ioi⟩
  convert hhh using 1
  ext w
  by_cases hw : a < w <;> simp [stepJump, Set.indicator, hw]

/-- Integration over the part after a cut, with arbitrary integrable factor.
This is the elementary step-signal identity, including cuts beyond the horizon. -/
theorem integral_stepJump_mul {a t v : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 t) :
    (∫ w in (0 : ℝ)..t, f w * stepJump a v w) =
      if a < t then (∫ w in a..t, f w) * v else 0 := by
  have hi := stepJump_mul_integrable (a := a) (v := v) hf
  by_cases hat : a < t
  · rw [ite_eq_left hat]
    have h0a : uIcc 0 a ⊆ uIcc 0 t := by
      rw [uIcc_of_le ha, uIcc_of_le ht]
      exact Icc_subset_Icc le_rfl hat.le
    have hat' : uIcc a t ⊆ uIcc 0 t := by
      rw [uIcc_of_le hat.le, uIcc_of_le ht]
      exact Icc_subset_Icc ha le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set h0a) (hi.mono_set hat')]
    have hz : (∫ w in (0 : ℝ)..a, f w * stepJump a v w) = 0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards [] with w hw
      rw [uIoc_of_le ha] at hw
      simp [stepJump, not_lt.mpr hw.2]
    rw [hz, zero_add, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with w hw
    rw [uIoc_of_le hat.le] at hw
    simp [stepJump, hw.1]
  · rw [ite_eq_right hat]
    apply intervalIntegral.integral_zero_ae
    filter_upwards [] with w hw
    rw [uIoc_of_le ht] at hw
    simp [stepJump, not_lt.mpr (hw.2.trans (not_lt.mp hat))]

/-- The exponential relaxation of one step, from the zero prehistory, is the
step height times one minus the surviving exponential after its nonnegative cut. -/
theorem expConv_stepJump {ν a t v : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    expConv ν 0 (stepJump a v) t =
      if a < t then v * (1 - Real.exp (-ν * (t - a))) else 0 := by
  rw [expConv_eq, mul_zero, zero_add]
  by_cases hat : a < t
  · rw [ite_eq_left hat]
    have split := intervalIntegral.integral_add_adjacent_intervals
      ((stepJump_integrable a v 0 a).continuousOn_mul
        (show ContinuousOn (fun w ↦ Real.exp (-ν * (t - w))) (uIcc 0 a) by fun_prop))
      ((stepJump_integrable a v a t).continuousOn_mul
        (show ContinuousOn (fun w ↦ Real.exp (-ν * (t - w))) (uIcc a t) by fun_prop))
    have hz : (∫ w in (0 : ℝ)..a, Real.exp (-ν * (t - w)) * stepJump a v w) = 0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards [] with w hw
      rw [uIoc_of_le ha] at hw
      simp [stepJump, not_lt.mpr hw.2]
    have hp : (∫ w in a..t, Real.exp (-ν * (t - w)) * stepJump a v w) =
        ∫ w in a..t, Real.exp (-ν * (t - w)) * v := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with w hw
      rw [uIoc_of_le hat.le] at hw
      simp [stepJump, hw.1]
    rw [← split, hz, zero_add, hp, intervalIntegral.integral_mul_const]
    have hd : ∀ w ∈ uIcc a t,
        HasDerivAt (fun w ↦ Real.exp (-ν * (t - w)) / ν)
          (Real.exp (-ν * (t - w))) w := by
      intro w _
      convert ((((hasDerivAt_id w).const_sub t).const_mul (-ν)).exp.div_const ν) using 1 <;>
        simp [hν.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun w ↦ Real.exp (-ν * (t - w))).intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero]
    field_simp
  · rw [ite_eq_right hat]
    have hz : (∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * stepJump a v w) = 0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards [] with w hw
      rw [uIoc_of_le ht] at hw
      simp [stepJump, not_lt.mpr (hw.2.trans (not_lt.mp hat))]
    rw [hz, mul_zero]

/-- PG1.7: one jump contributes at most its absolute height divided by the
relaxation rate to the integrated lag; a jump not yet shown contributes zero. -/
theorem stepJump_lag {ν a H v : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) (hH : 0 ≤ H) :
    (∫ t in (0 : ℝ)..H, |expConv ν 0 (stepJump a v) t - stepJump a v t|) ≤
      if a < H then |v| / ν else 0 := by
  have he : (∫ t in (0 : ℝ)..H,
      |expConv ν 0 (stepJump a v) t - stepJump a v t|) =
      ∫ t in (0 : ℝ)..H, Real.exp (-ν * (t-a)) * stepJump a |v| t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hH] at ht
    dsimp only
    rw [expConv_stepJump (v := v) hν ha ht.1]
    by_cases hat : a < t
    · simp only [stepJump, hat, ↓reduceIte]
      rw [show v * (1 - Real.exp (-ν * (t-a))) - v =
        -(v * Real.exp (-ν * (t-a))) by ring, abs_neg, abs_mul,
        abs_of_pos (Real.exp_pos _), mul_comm]
    · simp [stepJump, hat]
  rw [he, integral_stepJump_mul ha hH
    ((by fun_prop : Continuous fun t ↦ Real.exp (-ν * (t-a))).intervalIntegrable _ _)]
  by_cases hat : a < H
  · simp only [ite_eq_left hat]
    have hd : ∀ t ∈ uIcc a H,
        HasDerivAt (fun t ↦ -Real.exp (-ν * (t-a)) / ν)
          (Real.exp (-ν * (t-a))) t := by
      intro t _
      convert (((((hasDerivAt_id t).sub_const a).const_mul (-ν)).exp.neg).div_const ν)
        using 1 <;> simp [hν.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t ↦ Real.exp (-ν * (t-a))).intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero]
    have hp := mul_nonneg (Real.exp_pos (-ν * (H-a))).le (abs_nonneg v)
    apply (le_div_iff₀ hν).mpr
    field_simp
    simp only [neg_mul] at hp
    nlinarith
  · simp [hat]

/-- PG1.7: finite sums of jumps commute with relaxation from zero. The cuts
and heights are primitive display data, and may include the initial jump at zero. -/
theorem expConv_steps {K : Type*} [Fintype K] (ν : ℝ) (cut jump : K → ℝ) (t : ℝ) :
    expConv ν 0 (fun s ↦ ∑ k, stepJump (cut k) (jump k) s) t =
      ∑ k, expConv ν 0 (stepJump (cut k) (jump k)) t := by
  simp_rw [expConv_eq, mul_zero, zero_add]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum]
  · congr 1
    apply intervalIntegral.integral_congr
    intro s _
    simp [Finset.mul_sum]
  · intro k _
    exact (stepJump_integrable (cut k) (jump k) 0 t).continuousOn_mul (by fun_prop)

/-- PG1.7 on each prefix: the integrated lag of a finite step target is at
most the sum of absolute jumps already presented divided by ν. The first
presentation is a jump from zero, so the entering relaxation is paid explicitly. -/
theorem finite_step_lag {K : Type*} [Fintype K] {ν H : ℝ}
    (hν : 0 < ν) (hH : 0 ≤ H) (cut jump : K → ℝ) (hc : ∀ k, 0 ≤ cut k) :
    (∫ t in (0 : ℝ)..H,
      |expConv ν 0 (fun s ↦ ∑ k, stepJump (cut k) (jump k) s) t -
        ∑ k, stepJump (cut k) (jump k) t|) ≤
      (∑ k, if cut k < H then |jump k| else 0) / ν := by
  have his (k : K) := stepJump_integrable (cut k) (jump k) 0 H
  have hic (k : K) : IntervalIntegrable (expConv ν 0 (stepJump (cut k) (jump k))) volume 0 H :=
    (expConv_integral (ν := ν) (x₀ := 0) hH (his k)).1.continuousOn.intervalIntegrable
  have hia (k : K) := ((hic k).sub (his k)).abs
  have hf : IntervalIntegrable (fun s ↦ ∑ k, stepJump (cut k) (jump k) s) volume 0 H := by
    convert IntervalIntegrable.sum Finset.univ (fun k _ ↦ his k) using 1
    ext s
    simp
  calc
    _ ≤ ∫ t in (0 : ℝ)..H,
        ∑ k, |expConv ν 0 (stepJump (cut k) (jump k)) t - stepJump (cut k) (jump k) t| := by
      apply intervalIntegral.integral_mono_on hH
      · exact ((expConv_integral (ν := ν) (x₀ := 0) hH hf).1.continuousOn.intervalIntegrable.sub
          hf).abs
      · convert IntervalIntegrable.sum Finset.univ (fun k _ ↦ hia k) using 1
        ext s
        simp
      · intro t _
        rw [expConv_steps, ← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, ∫ t in (0 : ℝ)..H,
        |expConv ν 0 (stepJump (cut k) (jump k)) t - stepJump (cut k) (jump k) t| :=
      intervalIntegral.integral_finsetSum (fun k _ ↦ hia k)
    _ ≤ ∑ k, if cut k < H then |jump k| / ν else 0 :=
      Finset.sum_le_sum (fun k _ ↦ stepJump_lag hν (hc k) hH)
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp

/-- A finite vector display, specified by its cuts and actual jump vectors.
The jump from the zero prehistory at the first presentation is included. -/
def stepSignal {K : Type*} [Fintype K] {N : ℕ}
    (cut : K → ℝ) (jump : K → Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  ∑ k, stepJump (cut k) (jump k i) t

/-- The prefix sum of maximum-norm jumps, exactly V_X in PG1.7. Endpoint
values of a display have no effect on its integrated discrepancies. -/
def jumpVariation {K : Type*} [Fintype K] {N : ℕ}
    (cut : K → ℝ) (jump : K → Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ k, if cut k < t then ‖jump k‖ else 0

/-- PG1.7: the variation bill is nonnegative and increases with the prefix. -/
theorem jumpVariation_mono {K : Type*} [Fintype K] {N : ℕ}
    (cut : K → ℝ) (jump : K → Fin N → ℝ) :
    (∀ t, 0 ≤ jumpVariation cut jump t) ∧ Monotone (jumpVariation cut jump) := by
  constructor
  · intro t
    exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity
  · intro a b hab
    apply Finset.sum_le_sum
    intro k _
    by_cases ha : cut k < a
    · simp [ha, ha.trans_le hab]
    · simp only [ha, ↓reduceIte]
      split_ifs <;> positivity

/-- Each coordinate of the finite display is integrable on every interval. -/
theorem stepSignal_integrable {K : Type*} [Fintype K] {N : ℕ}
    (cut : K → ℝ) (jump : K → Fin N → ℝ) (i : Fin N) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ stepSignal cut jump t i) volume a b := by
  convert IntervalIntegrable.sum Finset.univ
    (fun k _ ↦ stepJump_integrable (cut k) (jump k i) a b) using 1
  ext t
  simp [stepSignal]

/-- A finite display times an integrable factor is integrable. This gives
the actual moving-gain dose without a regularity assumption on that gain's input. -/
theorem stepSignal_mul_integrable {K : Type*} [Fintype K] {N : ℕ}
    (cut : K → ℝ) (jump : K → Fin N → ℝ) (i : Fin N) {t : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 t) :
    IntervalIntegrable (fun s ↦ f s * stepSignal cut jump s i) volume 0 t := by
  convert IntervalIntegrable.sum Finset.univ
    (fun k _ ↦ stepJump_mul_integrable (a := cut k) (v := jump k i) hf) using 1
  ext s
  simp [stepSignal, Finset.mul_sum]

/-- PG1.7: each coordinate's integrated relaxation error is bounded by the
same maximum-norm prefix variation, with no future jump charged on that prefix. -/
theorem stepSignal_lag {K : Type*} [Fintype K] {N : ℕ} {ν H : ℝ}
    (hν : 0 < ν) (hH : 0 ≤ H) (cut : K → ℝ) (jump : K → Fin N → ℝ)
    (hc : ∀ k, 0 ≤ cut k) (i : Fin N) :
    (∫ t in (0 : ℝ)..H,
      |expConv ν 0 (fun s ↦ stepSignal cut jump s i) t - stepSignal cut jump t i|) ≤
      jumpVariation cut jump H / ν := by
  apply (finite_step_lag hν hH cut (fun k ↦ jump k i) hc).trans
  apply div_le_div_of_nonneg_right _ hν.le
  apply Finset.sum_le_sum
  intro k _
  split_ifs
  · exact norm_le_pi_norm (jump k) i
  · exact le_rfl

end
end MindFormal.Page
