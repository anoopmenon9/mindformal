import MindFormal.Tools.ReflectedLocality
set_option linter.style.header false

/-!
Localisation of the reflected equation of `ReflectedSDE`. The coefficients are Lipschitz only on
bounded sets of states, with a constant `lip R` on the ball of radius `R`, and of at most linear
growth (`EQUATIONS.md`, C1). Truncated at radius `R` (the state clamped to the box `[-R, R]^I`, the
ball of radius `R` in the sup norm) they are Lipschitz, with the same linear growth, so the
truncated equation has a unique solution on any horizon. The moment bound for linear growth
(Grönwall with a constant term) bounds the mean squared running maximum of every truncated solution
by one constant;
so the chance that the truncated solution leaves the ball of radius `R` before `T` is at most that
constant over `R²`. Up to its exit time, a truncated solution is the solution for any larger
radius (`ReflectedLocality`), and the coefficients it reads there are the original ones.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)

/-! ### Grönwall with a constant term -/

/-- The partial sums of the exponential series bound the iterates of `F ≤ A + C ∫ F`. -/
theorem le_series_of_le_add_integral {F : ℝ≥0 → ℝ≥0∞} {A : ℝ≥0∞} {C T : ℝ≥0}
    (hle : ∀ t, F t ≤ F T) (h : ∀ t, F t ≤ A + C * ∫⁻ u in Set.Ioc 0 (min t T), F u ∂timeMeasure) :
    ∀ n t, F t ≤ A * ((∑ k ∈ Finset.range n, (C * min t T) ^ k / k ! : ℝ≥0) : ℝ≥0∞)
      + F T * (((C * min t T) ^ n / n ! : ℝ≥0) : ℝ≥0∞) := by
  intro n
  induction n with
  | zero => intro t; simpa using hle t
  | succ n ih =>
    intro t
    set m := min t T
    have hpt : ∀ u ∈ Set.Ioc 0 m, F u ≤ ∑ k ∈ Finset.range n,
        A * ((C ^ k / k ! : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) ^ k
          + F T * ((C ^ n / n ! : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) ^ n := by
      intro u hu
      have h1 := ih u
      rw [min_eq_left (hu.2.trans (min_le_right t T))] at h1
      refine h1.trans (le_of_eq ?_)
      rw [ENNReal.ofNNReal_finsetSum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, ← ENNReal.coe_pow, ← ENNReal.coe_mul, mul_pow, div_mul_eq_mul_div]
      · rw [mul_assoc, ← ENNReal.coe_pow, ← ENNReal.coe_mul, mul_pow, div_mul_eq_mul_div]
    have hmeas : ∀ k, Measurable fun u : ℝ≥0 ↦ (u : ℝ≥0∞) ^ k :=
      fun k ↦ measurable_coe_nnreal_ennreal.pow_const k
    have hint : ∫⁻ u in Set.Ioc 0 m, (∑ k ∈ Finset.range n,
        A * ((C ^ k / k ! : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) ^ k
          + F T * ((C ^ n / n ! : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) ^ n) ∂timeMeasure
        = ∑ k ∈ Finset.range n, A * ((C ^ k / k ! * (m ^ (k + 1) / (k + 1)) : ℝ≥0) : ℝ≥0∞)
          + F T * ((C ^ n / n ! * (m ^ (n + 1) / (n + 1)) : ℝ≥0) : ℝ≥0∞) := by
      rw [lintegral_add_left (Finset.measurable_sum _ fun k _ ↦ (hmeas k).const_mul _),
        lintegral_finsetSum _ fun k _ ↦ (hmeas k).const_mul _,
        lintegral_const_mul _ (hmeas n), lintegral_Ioc_pow]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [lintegral_const_mul _ (hmeas k), lintegral_Ioc_pow, mul_assoc, ← ENNReal.coe_mul]
      · rw [mul_assoc, ← ENNReal.coe_mul]
    calc F t ≤ A + C * ∫⁻ u in Set.Ioc 0 m, F u ∂timeMeasure := h t
      _ ≤ A + C * ∫⁻ u in Set.Ioc 0 m, (∑ k ∈ Finset.range n,
          A * ((C ^ k / k ! : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) ^ k
            + F T * ((C ^ n / n ! : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) ^ n) ∂timeMeasure := by
          exact add_le_add le_rfl (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hpt) _)
      _ = A * ((∑ k ∈ Finset.range (n + 1), (C * m) ^ k / k ! : ℝ≥0) : ℝ≥0∞)
          + F T * (((C * m) ^ (n + 1) / (n + 1) ! : ℝ≥0) : ℝ≥0∞) := by
          rw [hint, Finset.sum_range_succ', mul_add, Finset.mul_sum, ENNReal.coe_add,
            ENNReal.ofNNReal_finsetSum, mul_add, Finset.mul_sum, ← add_assoc]
          have hk : ∀ k : ℕ, (C : ℝ≥0∞) * (A * ((C ^ k / k ! * (m ^ (k + 1) / (k + 1)) : ℝ≥0)
              : ℝ≥0∞)) = A * (((C * m) ^ (k + 1) / (k + 1) ! : ℝ≥0) : ℝ≥0∞) := by
            intro k
            rw [← mul_assoc, mul_comm (C : ℝ≥0∞) A, mul_assoc, ← ENNReal.coe_mul]
            congr 2
            rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ C]
            field_simp
            push_cast
            ring
          simp_rw [hk]
          rw [← mul_assoc (C : ℝ≥0∞), mul_comm (C : ℝ≥0∞) (F T), mul_assoc, ← ENNReal.coe_mul]
          have hn : C * (C ^ n / n ! * (m ^ (n + 1) / (n + 1)))
              = (C * m) ^ (n + 1) / (n + 1) ! := by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ C]
            field_simp
            push_cast
            ring
          rw [hn]
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.coe_one, mul_one]
          ring

/-- **Grönwall with a constant term**: if `F ≤ F T < ∞` and `F t ≤ A + C ∫_{(0, t ∧ T]} F`, then
`F T ≤ A exp(C T)`. -/
theorem le_exp_of_le_add_integral {F : ℝ≥0 → ℝ≥0∞} {A : ℝ≥0∞} {C T : ℝ≥0} (hT : F T < ∞)
    (hle : ∀ t, F t ≤ F T) (h : ∀ t, F t ≤ A + C * ∫⁻ u in Set.Ioc 0 (min t T), F u ∂timeMeasure) :
    F T ≤ A * ENNReal.ofReal (Real.exp (C * T)) := by
  have hb := le_series_of_le_add_integral hle h
  have hsum : ∀ n, ((∑ k ∈ Finset.range n, (C * T) ^ k / k ! : ℝ≥0) : ℝ≥0∞)
      ≤ ENNReal.ofReal (Real.exp (C * T)) := by
    intro n
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    exact Real.sum_le_exp_of_nonneg (by positivity) n
  have hlim : Tendsto (fun n : ℕ ↦ A * ENNReal.ofReal (Real.exp (C * T))
      + F T * (((C * T) ^ n / n ! : ℝ≥0) : ℝ≥0∞)) atTop
      (𝓝 (A * ENNReal.ofReal (Real.exp (C * T)) + F T * 0)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_ (Or.inr hT.ne))
    have h0 := FloorSemiring.tendsto_pow_div_factorial_atTop ((C * T : ℝ≥0) : ℝ)
    rw [← ENNReal.coe_zero]
    refine ENNReal.tendsto_coe.mpr (NNReal.tendsto_coe.mp ?_)
    simpa using h0
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  have h1 := hb n T
  rw [min_self] at h1
  exact h1.trans (by gcongr; exact hsum n)


/-! ### The clamp to a box, and truncated coefficients -/

section Clamp

variable {I : Type*} [Fintype I]

/-- The clamp of a state to the box `[-R, R]^I`, the closed ball of radius `R` in the sup norm. -/
def clampBox (R : ℝ≥0) (x : I → ℝ) : I → ℝ := fun i ↦ max (-(R : ℝ)) (min R (x i))

theorem clampBox_mem (R : ℝ≥0) (x : I → ℝ) : clampBox R x ∈ Metric.closedBall (0 : I → ℝ) R := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg R.coe_nonneg]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [R.coe_nonneg]) (min_le_left _ _)⟩

theorem clampBox_of_mem {R : ℝ≥0} {x : I → ℝ} (hx : x ∈ Metric.closedBall (0 : I → ℝ) R) :
    clampBox R x = x := by
  funext i
  have h := (pi_norm_le_iff_of_nonneg R.coe_nonneg).mp (mem_closedBall_zero_iff.mp hx) i
  rw [Real.norm_eq_abs, abs_le] at h
  simp only [clampBox, min_eq_right h.2, max_eq_right h.1]

theorem clampBox_lipschitz (R : ℝ≥0) : LipschitzWith 1 (clampBox (I := I) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_
  refine le_trans ?_ (dist_le_pi_dist x y i)
  rw [Real.dist_eq, Real.dist_eq, clampBox, clampBox, max_comm, max_comm (-(R : ℝ))]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h := abs_min_sub_min_le_max (R : ℝ) (x i) (R : ℝ) (y i)
  simpa using h

omit [Fintype I] in
theorem clampBox_zero (R : ℝ≥0) : clampBox R (0 : I → ℝ) = 0 := by
  funext i
  simp [clampBox]

theorem norm_clampBox_le (R : ℝ≥0) (x : I → ℝ) : ‖clampBox R x‖ ≤ ‖x‖ := by
  have h := (clampBox_lipschitz (I := I) R).dist_le_mul x 0
  rwa [clampBox_zero, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at h

end Clamp

namespace ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- **Coefficients Lipschitz on bounded sets, of at most linear growth** (C1): a drift and an
amplitude, predictable in `(s, ω)` at each state, Lipschitz on the ball of radius `R` with constant
`lip R`, and bounded by `K (1 + ‖x‖)`. -/
structure LocalCoeff (ℱ : Filtration ℝ≥0 mΩ) (I J : Type*) [Fintype I] [Fintype J] where
  /-- The drift `b(s, ω, x)`. -/
  drift : ℝ≥0 × Ω → (I → ℝ) → I → ℝ
  /-- The amplitude `σ(s, ω, x)`. -/
  amp : ℝ≥0 × Ω → (I → ℝ) → I → J → ℝ
  drift_meas : ∀ x, StronglyMeasurable[ℱ.predictable] fun z ↦ drift z x
  amp_meas : ∀ x, StronglyMeasurable[ℱ.predictable] fun z ↦ amp z x
  /-- The Lipschitz constant on the ball of radius `R`. -/
  lip : ℝ≥0 → ℝ≥0
  drift_lip : ∀ R z, LipschitzOnWith (lip R) (drift z) (Metric.closedBall 0 R)
  amp_lip : ∀ R z, LipschitzOnWith (lip R) (amp z) (Metric.closedBall 0 R)
  /-- The linear growth constant. -/
  K : ℝ≥0
  drift_growth : ∀ z x, ‖drift z x‖ ≤ K * (1 + ‖x‖)
  amp_growth : ∀ z x, ‖amp z x‖ ≤ K * (1 + ‖x‖)

namespace LocalCoeff

variable [Fintype I] [Fintype J] (c : LocalCoeff ℱ I J)

/-- A function Lipschitz on the ball of radius `R`, after the clamp to that ball, is Lipschitz. -/
theorem lipschitzWith_comp_clampBox {E : Type*} [PseudoMetricSpace E] {f : (I → ℝ) → E}
    {L R : ℝ≥0} (hf : LipschitzOnWith L f (Metric.closedBall 0 R)) :
    LipschitzWith L (f ∘ clampBox R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  refine (hf.dist_le_mul _ (clampBox_mem R x) _ (clampBox_mem R y)).trans ?_
  have h := (clampBox_lipschitz (I := I) R).dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at h
  exact mul_le_mul_of_nonneg_left h L.coe_nonneg

/-- **The coefficients truncated at radius `R`**: the state clamped to the ball of radius `R`. They
are Lipschitz with the constant `lip R`, and bounded by `K` at the zero state. -/
def truncate (R : ℝ≥0) : LipschitzCoeff ℱ I J where
  drift z x := c.drift z (clampBox R x)
  amp z x := c.amp z (clampBox R x)
  drift_meas x := c.drift_meas (clampBox R x)
  amp_meas x := c.amp_meas (clampBox R x)
  L := c.lip R
  drift_lip z := lipschitzWith_comp_clampBox (c.drift_lip R z)
  amp_lip z := lipschitzWith_comp_clampBox (c.amp_lip R z)
  K := c.K
  drift_zero z := by simpa [clampBox_zero] using c.drift_growth z 0
  amp_zero z := by simpa [clampBox_zero] using c.amp_growth z 0

/-- Inside the ball of radius `R`, the truncated coefficients are the original ones. -/
theorem truncate_eq {R : ℝ≥0} {x : I → ℝ} (hx : ‖x‖ ≤ R) (z : ℝ≥0 × Ω) :
    (c.truncate R).drift z x = c.drift z x ∧ (c.truncate R).amp z x = c.amp z x := by
  have h := clampBox_of_mem (mem_closedBall_zero_iff.mpr hx)
  exact ⟨by simp [truncate, h], by simp [truncate, h]⟩

/-- The truncated drift keeps the linear growth. -/
theorem truncate_drift_growth (R : ℝ≥0) (z : ℝ≥0 × Ω) (x : I → ℝ) :
    ‖(c.truncate R).drift z x‖ ≤ c.K * (1 + ‖x‖) :=
  (c.drift_growth z _).trans (by gcongr; exact norm_clampBox_le R x)

/-- The truncated amplitude keeps the linear growth. -/
theorem truncate_amp_growth (R : ℝ≥0) (z : ℝ≥0 × Ω) (x : I → ℝ) :
    ‖(c.truncate R).amp z x‖ ≤ c.K * (1 + ‖x‖) :=
  (c.amp_growth z _).trans (by gcongr; exact norm_clampBox_le R x)

end LocalCoeff

end ItoFiltration


namespace ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The integrand measure of the strip `(0,s] × Ω` is `|(0, s ∧ T]|`. -/
theorem predMeasure_cutSet_eq [IsProbabilityMeasure μ] (T s : ℝ≥0) :
    predMeasure ℱ μ T (cutSet s) = timeMeasure (Set.Ioc 0 (min s T)) := by
  rw [← Measure.restrict_apply_univ, predMeasure_restrict_cutSet,
    trim_measurableSet_eq _ MeasurableSet.univ, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ, measure_univ, mul_one]

namespace LipschitzCoeff

variable [Fintype I] [Fintype J] (c : LipschitzCoeff ℱ I J) {T : ℝ≥0} [IsProbabilityMeasure μ]
  (hB : BrownianFiltration μ ℱ B) (reflect : PathReflection I) {x₀ : Ω → I → ℝ}

/-- A coefficient of linear growth: its cut squared size is at most `2K²` times the strip's measure
plus the state's cut squared size. -/
theorem cut_growth_le {K : ℝ≥0} (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) {g : ℝ≥0 × Ω → ℝ≥0∞}
    (hg : ∀ᵐ z ∂(predMeasure ℱ μ T), g z ≤ K * (1 + ‖X z‖ₑ)) (s : ℝ≥0) :
    ∫⁻ z in cutSet s, g z ^ 2 ∂(predMeasure ℱ μ T)
      ≤ 2 * (K : ℝ≥0∞) ^ 2 * (timeMeasure (Set.Ioc 0 (min s T))
        + ∫⁻ z in cutSet s, ‖X z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) := by
  have hXm : Measurable[ℱ.predictable] fun z ↦ ‖X z‖ₑ ^ 2 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (Lp.stronglyMeasurable X).measurable.enorm.pow_const 2
  calc ∫⁻ z in cutSet s, g z ^ 2 ∂(predMeasure ℱ μ T)
      ≤ ∫⁻ z in cutSet s, 2 * (K : ℝ≥0∞) ^ 2 * (1 + ‖X z‖ₑ ^ 2) ∂(predMeasure ℱ μ T) := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [hg] with z hz
        calc g z ^ 2 ≤ ((K : ℝ≥0∞) * (1 + ‖X z‖ₑ)) ^ 2 := pow_le_pow_left₀ zero_le hz 2
          _ = (K : ℝ≥0∞) ^ 2 * (1 + ‖X z‖ₑ) ^ 2 := mul_pow _ _ _
          _ ≤ (K : ℝ≥0∞) ^ 2 * (2 * (1 ^ 2 + ‖X z‖ₑ ^ 2)) := by gcongr; exact add_sq_le_two _ _
          _ = 2 * (K : ℝ≥0∞) ^ 2 * (1 + ‖X z‖ₑ ^ 2) := by ring
    _ = 2 * (K : ℝ≥0∞) ^ 2 * (timeMeasure (Set.Ioc 0 (min s T))
        + ∫⁻ z in cutSet s, ‖X z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num)
          (ENNReal.pow_ne_top ENNReal.coe_ne_top)), lintegral_add_left measurable_const,
          lintegral_const, Measure.restrict_apply_univ, predMeasure_cutSet_eq, one_mul]

include hB in
/-- **The moment bound for linear growth.** If the drift and the amplitude grow at most like
`K (1 + ‖x‖)`, a solution's squared running maximum up to `T` has mean at most
`(3 lip² E‖x₀‖² + 6 lip² K² (T + 4|I||J|) T) exp(6 lip² K² (T + 4|I||J|) T)`, `lip` the
reflection's constant (`lip = 2` for the zero floor: `(12 E‖x₀‖² + 24 K² (T + 4|I||J|) T)
exp(24 K² (T + 4|I||J|) T)`), whatever the Lipschitz constant. -/
theorem moment_bound_growth (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) {K : ℝ≥0}
    (hb : ∀ z x, ‖c.drift z x‖ ≤ K * (1 + ‖x‖)) (ha : ∀ z x, ‖c.amp z x‖ ≤ K * (1 + ‖x‖))
    {Z : ℝ≥0 → Ω → I → ℝ} (hZ : c.IsSolution (μ := μ) (T := T) B reflect x₀ Z) :
    ∫⁻ ω, (⨆ t ≤ T, ‖Z t ω‖ₑ) ^ 2 ∂μ
      ≤ (((3 * reflect.lip ^ 2 : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ
          + ((6 * reflect.lip ^ 2 * K ^ 2 * (T + 4 * (Fintype.card I * Fintype.card J)) * T
            : ℝ≥0) : ℝ≥0∞))
        * ENNReal.ofReal (Real.exp
          ((6 * reflect.lip ^ 2 * K ^ 2 * (T + 4 * (Fintype.card I * Fintype.card J)) : ℝ≥0)
            * T)) := by
  obtain ⟨hc, had, hm, heq⟩ := hZ
  set X := hm.toLp _
  set U := c.freePath B x₀ X
  set C : ℝ≥0 := 6 * reflect.lip ^ 2 * K ^ 2 * (T + 4 * (Fintype.card I * Fintype.card J))
  set E := ∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ
  set ψ : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ ω, (⨆ r ≤ s, ‖Z r ω‖ₑ) ^ 2 ∂μ
  have hZp : StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ Z z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous had
      fun ω _ ↦ (hc ω).continuousWithinAt
  -- frozen after `T`
  have hfrz : ∀ᵐ ω ∂μ, ∀ r, Z r ω = Z (min r T) ω := by
    filter_upwards [heq] with ω hω r
    rw [hω r, hω (min r T)]
    exact (reflectPath_min reflect T _ r).symm
  -- (a) the reflection at most doubles the free path
  have ha' : ∀ s, ψ s ≤ (reflect.lip : ℝ≥0∞) ^ 2 * ∫⁻ ω, (⨆ r ≤ s, ‖U r ω‖ₑ) ^ 2 ∂μ := by
    intro s
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [heq, c.continuous_freePath hB x₀ X] with ω h1 h2
    have hle : (⨆ r ≤ s, ‖Z r ω‖ₑ) ≤ reflect.lip * ⨆ r ≤ s, ‖U r ω‖ₑ := by
      refine iSup₂_le fun r hr ↦ ?_
      rw [h1 r]
      refine (enorm_reflectPath_le reflect T h2 r).trans ?_
      exact mul_le_mul_right (biSup_mono (f := fun r ↦ ‖U r ω‖ₑ)
        fun r' (hr' : r' ≤ r) ↦ hr'.trans hr) (reflect.lip : ℝ≥0∞)
    calc (⨆ r ≤ s, ‖Z r ω‖ₑ) ^ 2 ≤ (reflect.lip * ⨆ r ≤ s, ‖U r ω‖ₑ) ^ 2 :=
          pow_le_pow_left₀ zero_le hle 2
      _ = (reflect.lip : ℝ≥0∞) ^ 2 * (⨆ r ≤ s, ‖U r ω‖ₑ) ^ 2 := by ring
  -- (d) the state's cut squared size is at most the integral of `ψ`
  have hX : ∀ s, ∫⁻ z in cutSet s, ‖X z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
      ≤ ∫⁻ u in Set.Ioc 0 (min s T), ψ u ∂timeMeasure := by
    intro s
    have hg : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ ‖Z z.1 z.2‖ₑ ^ 2 := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact hZp.measurable.enorm.pow_const 2
    have hcongr : ∫⁻ z in cutSet s, ‖X z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        = ∫⁻ z in cutSet s, ‖Z z.1 z.2‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hm.coeFn_toLp] with z hz
      rw [hz]
    rw [hcongr, lintegral_cutSet' hg]
    refine lintegral_mono fun u ↦ lintegral_mono fun ω ↦ pow_le_pow_left₀ zero_le ?_ 2
    exact le_iSup₂ (f := fun r (_ : r ≤ u) ↦ ‖Z r ω‖ₑ) u le_rfl
  -- (b)+(c)+(d): the recursive bound
  have hrec : ∀ s, ψ s ≤ (((3 * reflect.lip ^ 2 : ℝ≥0) : ℝ≥0∞) * E + ((C * T : ℝ≥0) : ℝ≥0∞))
      + C * ∫⁻ u in Set.Ioc 0 (min s T), ψ u ∂timeMeasure := by
    intro s
    set tm := timeMeasure (Set.Ioc 0 (min s T))
    set Iψ := ∫⁻ u in Set.Ioc 0 (min s T), ψ u ∂timeMeasure
    have htm : tm ≤ T := by
      simp only [tm]
      rw [timeMeasure_Ioc_zero]; exact_mod_cast min_le_right s T
    have hbd : ∫⁻ z in cutSet s, ‖c.drift z (X z)‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        ≤ 2 * (K : ℝ≥0∞) ^ 2 * (tm + Iψ) := by
      refine (cut_growth_le (K := K) X (Eventually.of_forall fun z ↦ ?_) s).trans ?_
      · rw [← ofReal_norm, ← ofReal_norm]
        calc ENNReal.ofReal ‖c.drift z (X z)‖ ≤ ENNReal.ofReal (K * (1 + ‖X z‖)) :=
              ENNReal.ofReal_le_ofReal (hb z (X z))
          _ = K * (1 + ENNReal.ofReal ‖X z‖) := by
              rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_add zero_le_one (norm_nonneg _),
                ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
      · gcongr; exact hX s
    have hamp : ∀ i k, ∫⁻ z in cutSet s, ‖c.ampLp X i k z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        ≤ 2 * (K : ℝ≥0∞) ^ 2 * (tm + Iψ) := by
      intro i k
      refine (cut_growth_le (K := K) X ?_ s).trans ?_
      · filter_upwards [c.coeFn_ampLp X i k] with z hz
        rw [hz, ← ofReal_norm, ← ofReal_norm]
        have h1 : ‖c.amp z (X z) i k‖ ≤ ‖c.amp z (X z)‖ :=
          (norm_le_pi_norm (c.amp z (X z) i) k).trans (norm_le_pi_norm (c.amp z (X z)) i)
        calc ENNReal.ofReal ‖c.amp z (X z) i k‖ ≤ ENNReal.ofReal (K * (1 + ‖X z‖)) :=
              ENNReal.ofReal_le_ofReal (h1.trans (ha z (X z)))
          _ = K * (1 + ENNReal.ofReal ‖X z‖) := by
              rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_add zero_le_one (norm_nonneg _),
                ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
      · gcongr; exact hX s
    have hsum : ∑ i : I, ∑ k : J, ∫⁻ z in cutSet s, ‖c.ampLp X i k z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        ≤ (Fintype.card I * Fintype.card J) * (2 * (K : ℝ≥0∞) ^ 2 * (tm + Iψ)) := by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hamp i k).trans
        (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    calc ψ s ≤ (reflect.lip : ℝ≥0∞) ^ 2 * ∫⁻ ω, (⨆ r ≤ s, ‖U r ω‖ₑ) ^ 2 ∂μ := ha' s
      _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (3 * (E + tm * ∫⁻ z in cutSet s, ‖c.drift z (X z)‖ₑ ^ 2
            ∂(predMeasure ℱ μ T)
          + 4 * ∑ i, ∑ k, ∫⁻ z in cutSet s, ‖c.ampLp X i k z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))) := by
          gcongr
          exact c.lintegral_iSup_freePath_sq hB hx₀ X s
      _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (3 * (E + tm * (2 * (K : ℝ≥0∞) ^ 2 * (tm + Iψ))
          + 4 * ((Fintype.card I * Fintype.card J) * (2 * (K : ℝ≥0∞) ^ 2 * (tm + Iψ))))) := by
          gcongr
      _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (3 * (E + T * (2 * (K : ℝ≥0∞) ^ 2 * (T + Iψ))
          + 4 * ((Fintype.card I * Fintype.card J) * (2 * (K : ℝ≥0∞) ^ 2 * (T + Iψ))))) := by
          gcongr
      _ = (((3 * reflect.lip ^ 2 : ℝ≥0) : ℝ≥0∞) * E + ((C * T : ℝ≥0) : ℝ≥0∞)) + C * Iψ := by
          simp only [C]
          push_cast
          ring
  -- (f) finiteness and monotonicity
  have hfin : ψ T < ∞ := (ha' T).trans_lt (ENNReal.mul_lt_top
    (ENNReal.pow_lt_top ENNReal.coe_lt_top) (c.lintegral_iSup_freePath_sq_lt_top hB hx₀ hx₀2 X T))
  have hle : ∀ t, ψ t ≤ ψ T := by
    intro t
    refine lintegral_mono_ae ?_
    filter_upwards [hfrz] with ω hω
    refine pow_le_pow_left₀ zero_le (iSup₂_le fun r _ ↦ ?_) 2
    rw [hω r]
    exact le_iSup₂ (f := fun r (_ : r ≤ T) ↦ ‖Z r ω‖ₑ) (min r T) (min_le_right r T)
  exact le_exp_of_le_add_integral hfin hle hrec

end LipschitzCoeff

end ItoFiltration


/-! ### Exit times -/

section Exit

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} [Fintype I]

open Classical in
/-- **The exit time** of a path from the open ball of radius `R`: the first time its size reaches
`R`, or `⊤` if it never does. -/
def exitTime (Z : ℝ≥0 → Ω → I → ℝ) (R : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  if ∃ s, (R : ℝ) ≤ ‖Z s ω‖ then ((sInf {s | (R : ℝ) ≤ ‖Z s ω‖} : ℝ≥0) : WithTop ℝ≥0) else ⊤

omit mΩ in
/-- For a continuous path, the exit time is at most `t` exactly when the size reaches `R` by `t`. -/
theorem exitTime_le_iff {Z : ℝ≥0 → Ω → I → ℝ} {R : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ Z t ω) (t : ℝ≥0) :
    exitTime Z R ω ≤ t ↔ ∃ s ≤ t, (R : ℝ) ≤ ‖Z s ω‖ := by
  classical
  have hclosed : IsClosed {s : ℝ≥0 | (R : ℝ) ≤ ‖Z s ω‖} :=
    isClosed_le continuous_const (continuous_norm.comp hc)
  by_cases h : ∃ s, (R : ℝ) ≤ ‖Z s ω‖
  · simp only [exitTime, h, ↓reduceIte, WithTop.coe_le_coe]
    constructor
    · intro hle
      exact ⟨_, hle, hclosed.csInf_mem h (OrderBot.bddBelow _)⟩
    · rintro ⟨s, hst, hs⟩
      exact (csInf_le (OrderBot.bddBelow {s : ℝ≥0 | (R : ℝ) ≤ ‖Z s ω‖})
        (show s ∈ {s : ℝ≥0 | (R : ℝ) ≤ ‖Z s ω‖} from hs)).trans hst
  · simp only [exitTime, h, ↓reduceIte, top_le_iff, WithTop.coe_ne_top, false_iff]
    rintro ⟨s, -, hs⟩
    exact h ⟨s, hs⟩

omit mΩ in
/-- Before its exit time, the path is inside the ball. -/
theorem norm_lt_of_lt_exitTime {Z : ℝ≥0 → Ω → I → ℝ} {R : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ Z t ω) {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) < exitTime Z R ω) :
    ‖Z s ω‖ < R := by
  by_contra h
  push Not at h
  exact absurd ((exitTime_le_iff hc s).mpr ⟨s, le_rfl, h⟩) (not_le.mpr hs)

omit mΩ in
/-- At positive times up to its exit time, the path is in the closed ball. -/
theorem norm_le_of_le_exitTime {Z : ℝ≥0 → Ω → I → ℝ} {R : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ Z t ω) {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : WithTop ℝ≥0) ≤ exitTime Z R ω) : ‖Z s ω‖ ≤ R := by
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
  refine le_of_tendsto ((continuous_norm.comp hc).continuousWithinAt (s := Set.Iio s)).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r < s)
  exact (norm_lt_of_lt_exitTime hc ((WithTop.coe_lt_coe.mpr hr).trans_le hs)).le

/-- **The exit time of a continuous adapted process is a stopping time.** -/
theorem isStoppingTime_exitTime {Z : ℝ≥0 → Ω → I → ℝ} (hZ : StronglyAdapted ℱ Z)
    (hc : ∀ ω, Continuous fun t ↦ Z t ω) (R : ℝ≥0) : IsStoppingTime ℱ (exitTime Z R) := by
  intro i
  have hiff : ∀ ω, exitTime Z R ω ≤ i
      ↔ ENNReal.ofReal R ≤ ⨆ q : ℚ, ‖Z (rationalGridTime i q) ω‖ₑ := by
    intro ω
    rw [exitTime_le_iff (hc ω)]
    constructor
    · rintro ⟨s, hs, hR⟩
      have hg := enorm_le_iSup_grid (f := fun t ↦ ‖Z t ω‖) (continuous_norm.comp (hc ω)) hs
      simp only [enorm_norm] at hg
      refine le_trans ?_ hg
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hR
    · intro hR
      obtain ⟨s, hs, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := i)).exists_isMaxOn
        ⟨0, le_rfl, zero_le⟩ (continuous_norm.comp (hc ω)).continuousOn
      refine ⟨s, hs.2, ?_⟩
      have hle : (⨆ q : ℚ, ‖Z (rationalGridTime i q) ω‖ₑ) ≤ ‖Z s ω‖ₑ := by
        refine iSup_le fun q ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hmax ⟨zero_le, min_le_right _ _⟩)
      have h := hR.trans hle
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at h
  have hset : {ω | exitTime Z R ω ≤ i}
      = {ω | ENNReal.ofReal R ≤ ⨆ q : ℚ, ‖Z (rationalGridTime i q) ω‖ₑ} := by
    ext ω; exact hiff ω
  rw [hset]
  have hm : ∀ q : ℚ, Measurable[ℱ i] fun ω ↦ ‖Z (rationalGridTime i q) ω‖ₑ := fun q ↦ by
    let : MeasurableSpace Ω := ℱ i
    exact (((hZ _).mono (ℱ.mono (min_le_right _ _))).measurable).enorm
  let : MeasurableSpace Ω := ℱ i
  exact measurableSet_le measurable_const (Measurable.iSup hm)

end Exit


namespace ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace LocalCoeff

variable [Fintype I] [Fintype J] (c : LocalCoeff ℱ I J) {T : ℝ≥0} [IsProbabilityMeasure μ]
  (hB : BrownianFiltration μ ℱ B) (reflect : PathReflection I) {x₀ : Ω → I → ℝ}

/-- The moment constant `(3 lip² E‖x₀‖² + 6 lip² K² (T + 4|I||J|) T)
exp(6 lip² K² (T + 4|I||J|) T)`, the same for every truncation radius. -/
def momentConst (c : LocalCoeff ℱ I J) (reflect : PathReflection I) (μ : Measure Ω) (T : ℝ≥0)
    (x₀ : Ω → I → ℝ) : ℝ≥0∞ :=
  (((3 * reflect.lip ^ 2 : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ
      + ((6 * reflect.lip ^ 2 * c.K ^ 2 * (T + 4 * (Fintype.card I * Fintype.card J)) * T
        : ℝ≥0) : ℝ≥0∞))
    * ENNReal.ofReal (Real.exp
      ((6 * reflect.lip ^ 2 * c.K ^ 2 * (T + 4 * (Fintype.card I * Fintype.card J)) : ℝ≥0)
        * T))

include hB in
/-- **Localisation.** For coefficients Lipschitz only on bounded sets and of at most linear growth
(C1), every null set known at time `0` and a start known at time `0` and in `L²`: for each radius
`n` the equation truncated at `n` has a unique solution `Z n` on `[0,T]`; up to its exit time from
the ball of radius `n` (at positive times) it reads the original coefficients, and it is the
solution for every larger radius; its exit time is a stopping time, and by the moment bound the
chance of exiting by `T` is at most `M / n²` with `M` the same for every `n`; so almost surely some
`Z n` never exits by `T`, and on `[0,T]` it solves the equation with the original coefficients. -/
theorem localisation (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) :
    ∃ Z : ℕ → ℝ≥0 → Ω → I → ℝ,
      (∀ n : ℕ, (c.truncate n).IsSolution (μ := μ) (T := T) B reflect x₀ (Z n)) ∧
      (∀ (n : ℕ) (Z' : ℝ≥0 → Ω → I → ℝ),
        (c.truncate n).IsSolution (μ := μ) (T := T) B reflect x₀ Z' →
          ∀ᵐ ω ∂μ, ∀ t, Z' t ω = Z n t ω) ∧
      (∀ n : ℕ, IsStoppingTime ℱ (exitTime (Z n) n)) ∧
      (∀ (n : ℕ) (ω : Ω) (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ exitTime (Z n) n ω →
        (c.truncate n).drift (s, ω) (Z n s ω) = c.drift (s, ω) (Z n s ω) ∧
          (c.truncate n).amp (s, ω) (Z n s ω) = c.amp (s, ω) (Z n s ω)) ∧
      (∀ n m : ℕ, n ≤ m → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ exitTime (Z n) n ω →
        Z n t ω = Z m t ω) ∧
      (∀ n : ℕ, (n : ℝ≥0∞) ^ 2 * μ {ω | exitTime (Z n) n ω ≤ T} ≤ c.momentConst reflect μ T x₀) ∧
      c.momentConst reflect μ T x₀ < ∞ ∧
      (∀ᵐ ω ∂μ, ∃ n : ℕ, (T : WithTop ℝ≥0) < exitTime (Z n) n ω) := by
  choose Z hZ huniq using fun n : ℕ ↦
    (c.truncate n).exists_unique_solution (T := T) hB reflect hnull hx₀ hx₀2
  have hstop : ∀ n : ℕ, IsStoppingTime ℱ (exitTime (Z n) n) :=
    fun n ↦ isStoppingTime_exitTime (hZ n).2.1 (hZ n).1 n
  have hread : ∀ (n : ℕ) (ω : Ω) (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ exitTime (Z n) n ω →
      (c.truncate n).drift (s, ω) (Z n s ω) = c.drift (s, ω) (Z n s ω) ∧
        (c.truncate n).amp (s, ω) (Z n s ω) = c.amp (s, ω) (Z n s ω) :=
    fun n ω s hs0 hs ↦ c.truncate_eq (norm_le_of_le_exitTime ((hZ n).1 ω) hs0 hs) (s, ω)
  have hfin : c.momentConst reflect μ T x₀ < ∞ := by
    refine ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top
      (lintegral_sq_lt_top hx₀2), ENNReal.coe_lt_top⟩) ENNReal.ofReal_lt_top
  have hexit : ∀ n : ℕ, (n : ℝ≥0∞) ^ 2 * μ {ω | exitTime (Z n) n ω ≤ T}
      ≤ c.momentConst reflect μ T x₀ := by
    intro n
    have hm : ∀ t, Measurable fun ω ↦ ‖Z n t ω‖ₑ := fun t ↦
      (((hZ n).2.1 t).mono (ℱ.le t)).measurable.enorm
    have hae := (aemeasurable_iSup_le (μ := μ) hm (Eventually.of_forall (hZ n).1) T).pow_const 2
    have hsub : {ω | exitTime (Z n) n ω ≤ T}
        ⊆ {ω | (n : ℝ≥0∞) ^ 2 ≤ (⨆ t ≤ T, ‖Z n t ω‖ₑ) ^ 2} := by
      intro ω hω
      obtain ⟨s, hs, hR⟩ := (exitTime_le_iff ((hZ n).1 ω) T).mp hω
      change (n : ℝ≥0∞) ^ 2 ≤ (⨆ t ≤ T, ‖Z n t ω‖ₑ) ^ 2
      refine pow_le_pow_left₀ (zero_le : (0 : ℝ≥0∞) ≤ _) ?_ 2
      refine le_trans ?_ (le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ‖Z n t ω‖ₑ) s hs)
      rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hR)
    calc (n : ℝ≥0∞) ^ 2 * μ {ω | exitTime (Z n) n ω ≤ T}
        ≤ (n : ℝ≥0∞) ^ 2 * μ {ω | (n : ℝ≥0∞) ^ 2 ≤ (⨆ t ≤ T, ‖Z n t ω‖ₑ) ^ 2} := by
          gcongr
      _ ≤ ∫⁻ ω, (⨆ t ≤ T, ‖Z n t ω‖ₑ) ^ 2 ∂μ := mul_meas_ge_le_lintegral₀ hae _
      _ ≤ c.momentConst reflect μ T x₀ :=
          (c.truncate n).moment_bound_growth hB reflect hx₀ hx₀2
            (c.truncate_drift_growth n) (c.truncate_amp_growth n) (hZ n)
  refine ⟨Z, hZ, huniq, hstop, hread, fun n m hnm ↦ ?_, hexit, hfin, ?_⟩
  · refine (c.truncate n).eq_of_agree_until hB (hstop n) hnull reflect (c.truncate m) (hZ n)
      (hZ m) (Eventually.of_forall fun ω s hs0 hs ↦ ?_)
    have hn := norm_le_of_le_exitTime ((hZ n).1 ω) hs0 hs
    have hm : ‖Z n s ω‖ ≤ (m : ℝ≥0) := hn.trans (by exact_mod_cast hnm)
    rw [(c.truncate_eq hn (s, ω)).1, (c.truncate_eq hm (s, ω)).1,
      (c.truncate_eq hn (s, ω)).2, (c.truncate_eq hm (s, ω)).2]
    exact ⟨rfl, rfl⟩
  · -- the chance of exiting by `T` for every radius is zero
    have hnull' : μ (⋂ n : ℕ, {ω | exitTime (Z n) n ω ≤ T}) = 0 := by
      have hle : ∀ n : ℕ, (n : ℝ≥0∞) * μ (⋂ n : ℕ, {ω | exitTime (Z n) n ω ≤ T})
          ≤ c.momentConst reflect μ T x₀ := by
        intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · calc (n : ℝ≥0∞) * μ (⋂ n : ℕ, {ω | exitTime (Z n) n ω ≤ T})
              ≤ (n : ℝ≥0∞) ^ 2 * μ {ω | exitTime (Z n) n ω ≤ T} := by
                gcongr
                · rw [sq]
                  exact le_mul_of_one_le_left zero_le (by exact_mod_cast hn)
                · exact Set.iInter_subset _ n
            _ ≤ c.momentConst reflect μ T x₀ := hexit n
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hne hfin.ne
      exact absurd (hle n) (not_le.mpr hn)
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hnull'
    simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hω
    exact Set.mem_iInter.mpr hω

end LocalCoeff

end ItoFiltration

end
end MindFormal
