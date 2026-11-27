import MindFormal.Tools.A764RetentionMonotone.Shapes
set_option linter.style.header false

/-! Each spectral condition of the linear-read test is needed, and canceled modes
do not count: four two-dimensional constant-coefficient systems. -/

namespace MindFormal.A764RetentionMonotone
noncomputable section
open Set MeasureTheory Polynomial
open scoped NNReal ENNReal

/-- The positive exponential mixtures over delay. -/
def IsMixture (F : ℝ → ℝ) : Prop :=
  ∃ ρ : Measure ℝ≥0, IsFiniteMeasure ρ ∧
    ∀ d : ℝ, 0 ≤ d → F d = ∫ z, Real.exp (-(d * (z : ℝ))) ∂ρ

/-- A read vanishing at zero delay but not identically is no positive mixture. -/
theorem not_mixture_of_zero {F : ℝ → ℝ} (h0 : F 0 = 0) {t : ℝ} (ht : 0 ≤ t) (hFt : F t ≠ 0) :
    ¬ IsMixture F := by
  rintro ⟨ρ, hρ, hF⟩
  have h1 := hF 0 le_rfl
  simp only [zero_mul, neg_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one,
    h0] at h1
  have hz : ρ = 0 := Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (measure_ne_top ρ _)).mp h1.symm)
  exact hFt (by rw [hF t ht, hz, integral_zero_measure])

/-- A read negative at some delay is no positive mixture. -/
theorem not_mixture_of_neg {F : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hFt : F t < 0) : ¬ IsMixture F := by
  rintro ⟨ρ, hρ, hF⟩
  rw [hF t ht] at hFt
  exact (integral_nonneg fun z ↦ (Real.exp_pos _).le).not_gt hFt

theorem hasDerivAt_exp_neg_mul (a d : ℝ) :
    HasDerivAt (fun d ↦ Real.exp (-(a * d))) (-a * Real.exp (-(a * d))) d := by
  have h : HasDerivAt (fun d ↦ -(a * d)) (-a) d := by
    convert (hasDerivAt_id' d).const_mul (-a) using 1
    · funext y; ring
    · ring
  convert h.exp using 1
  ring

/-- `Y₁' = -Y₁`, `Y₂' = Y₂`: a decay mode and a growing mode. -/
def cancelA : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, 1]
def cancelY (d : ℝ) : Fin 2 → ℝ := ![Real.exp (-(1 * d)), Real.exp (-((-1) * d))]
/-- `Y₁' = -Y₁ + Y₂`, `Y₂' = -Y₂`: one defective decay mode. -/
def jordanA : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, -1]
def jordanY (d : ℝ) : Fin 2 → ℝ := ![d * Real.exp (-(1 * d)), Real.exp (-(1 * d))]
/-- `Y₁' = -Y₁`, `Y₂' = -2 Y₂`: two real decay modes. -/
def pairA : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
def pairY (d : ℝ) : Fin 2 → ℝ := ![Real.exp (-(1 * d)), Real.exp (-(2 * d))]
/-- `Y₁' = -Y₁ - Y₂`, `Y₂' = Y₁ - Y₂`: the complex modes `-1 ± i`. -/
def rotA : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 1, -1]
def rotY (d : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-(1 * d)) * Real.cos d, Real.exp (-(1 * d)) * Real.sin d]

/-- **Canceled modes do not count.** The growing mode `1` of `cancelA` is an
eigenvalue that is no decay rate, yet the read through `Y₁` alone is the single
exponential `e^{-d}`, a positive mixture. -/
theorem canceled_mode :
    (∀ d, HasDerivAt cancelY (cancelA.mulVec (cancelY d)) d) ∧ cancelA.charpoly.IsRoot 1 ∧
      IsMixture (fun d ↦ ![1, 0] ⬝ᵥ cancelY d) := by
  refine ⟨fun d ↦ ?_, ?_, ?_⟩
  · rw [hasDerivAt_pi, Fin.forall_fin_two]
    constructor
    · change HasDerivAt (fun d ↦ Real.exp (-(1 * d))) _ d
      convert hasDerivAt_exp_neg_mul 1 d using 1
      simp [cancelA, cancelY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change HasDerivAt (fun d ↦ Real.exp (-((-1) * d))) _ d
      convert hasDerivAt_exp_neg_mul (-1) d using 1
      simp [cancelA, cancelY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [cancelA, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  · refine ⟨Measure.dirac 1, inferInstance, fun d _ ↦ ?_⟩
    simp [cancelY, dotProduct, Fin.sum_univ_two, integral_dirac]

/-- **A surviving Jordan polynomial.** The only eigenvalue of `jordanA` is at the
decay rate `1`, but the read `d e^{-d}` is no positive mixture. -/
theorem jordan_mode :
    (∀ d, HasDerivAt jordanY (jordanA.mulVec (jordanY d)) d) ∧
      ¬ IsMixture (fun d ↦ ![1, 0] ⬝ᵥ jordanY d) := by
  refine ⟨fun d ↦ ?_, ?_⟩
  · rw [hasDerivAt_pi, Fin.forall_fin_two]
    constructor
    · change HasDerivAt (fun d ↦ d * Real.exp (-(1 * d))) _ d
      convert (hasDerivAt_id' d).mul (hasDerivAt_exp_neg_mul 1 d) using 1
      simp [jordanA, jordanY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · change HasDerivAt (fun d ↦ Real.exp (-(1 * d))) _ d
      convert hasDerivAt_exp_neg_mul 1 d using 1
      simp [jordanA, jordanY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine not_mixture_of_zero (t := 1) ?_ zero_le_one ?_
    · simp [jordanY, dotProduct, Fin.sum_univ_two]
    · simp [jordanY, dotProduct, Fin.sum_univ_two, Real.exp_ne_zero]

/-- **A negative residue.** Both poles of `pairA` are real decay rates, but the
read `e^{-d} - e^{-2d}` puts a negative residue on the rate `2` and is no positive
mixture. -/
theorem negative_residue :
    (∀ d, HasDerivAt pairY (pairA.mulVec (pairY d)) d) ∧
      ¬ IsMixture (fun d ↦ ![1, -1] ⬝ᵥ pairY d) := by
  refine ⟨fun d ↦ ?_, ?_⟩
  · rw [hasDerivAt_pi, Fin.forall_fin_two]
    constructor
    · change HasDerivAt (fun d ↦ Real.exp (-(1 * d))) _ d
      convert hasDerivAt_exp_neg_mul 1 d using 1
      simp [pairA, pairY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change HasDerivAt (fun d ↦ Real.exp (-(2 * d))) _ d
      convert hasDerivAt_exp_neg_mul 2 d using 1
      simp [pairA, pairY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine not_mixture_of_zero (t := 1) ?_ zero_le_one ?_
    · simp [pairY, dotProduct, Fin.sum_univ_two]
    · simp only [pairY, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, one_mul, neg_mul]
      have : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
      norm_num
      intro h
      linarith

/-- **Complex poles.** The poles of `rotA` are `-1 ± i`; the read `e^{-d} cos d`
is negative at `d = π` and is no positive mixture. -/
theorem complex_mode :
    (∀ d, HasDerivAt rotY (rotA.mulVec (rotY d)) d) ∧
      ¬ IsMixture (fun d ↦ ![1, 0] ⬝ᵥ rotY d) := by
  refine ⟨fun d ↦ ?_, ?_⟩
  · rw [hasDerivAt_pi, Fin.forall_fin_two]
    constructor
    · change HasDerivAt (fun d ↦ Real.exp (-(1 * d)) * Real.cos d) _ d
      convert (hasDerivAt_exp_neg_mul 1 d).mul (Real.hasDerivAt_cos d) using 1
      simp [rotA, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change HasDerivAt (fun d ↦ Real.exp (-(1 * d)) * Real.sin d) _ d
      convert (hasDerivAt_exp_neg_mul 1 d).mul (Real.hasDerivAt_sin d) using 1
      simp [rotA, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · refine not_mixture_of_neg (t := Real.pi) Real.pi_pos.le ?_
    simp [rotY, dotProduct, Fin.sum_univ_two, Real.exp_pos]

/-- **Positive weights are what make a finite band a mixture.** A finite exponential
sum over distinct rates is a positive mixture exactly when every weight is
nonnegative. -/
theorem finite_sum_mixture_iff {ι : Type*} [Fintype ι] {r : ι → ℝ≥0}
    (hr : Function.Injective r) (c : ι → ℝ) :
    IsMixture (fun d ↦ ∑ i, c i * Real.exp (-(d * (r i : ℝ)))) ↔ ∀ i, 0 ≤ c i := by
  classical
  constructor
  · rintro ⟨ρ, hρ, hF⟩
    beta_reduce at hF
    by_contra hneg
    obtain ⟨j, hj⟩ := not_forall.mp hneg
    replace hj : c j < 0 := lt_of_not_ge hj
    set νn := ∑ i ∈ Finset.univ.filter (fun i ↦ c i < 0),
      ENNReal.ofReal (-c i) • Measure.dirac (r i)
    set νp := ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ c i < 0),
      ENNReal.ofReal (c i) • Measure.dirac (r i)
    have hfin_n : IsFiniteMeasure νn := by
      constructor
      simp only [νn, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
    have hfin_p : IsFiniteMeasure νp := by
      constructor
      simp only [νp, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
    have hint : ∀ (S : Finset ι) (w : ι → ℝ) (d : ℝ),
        ∫ z, Real.exp (-(d * (z : ℝ))) ∂(∑ i ∈ S, ENNReal.ofReal (w i) • Measure.dirac (r i)) =
          ∑ i ∈ S, (ENNReal.ofReal (w i)).toReal * Real.exp (-(d * (r i : ℝ))) := by
      intro S w d
      rw [integral_finsetSum_measure]
      · simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
      · intro i _
        exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
    have hrep1 : TauCeti.RepresentsLaplace (ρ + νn)
        (fun d ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ c i < 0),
          c i * Real.exp (-(d * (r i : ℝ)))) := by
      refine ⟨inferInstance, fun d hd ↦ ?_⟩
      beta_reduce
      rw [TauCeti.laplaceTransform, integral_add_measure
        (TauCeti.integrable_exp_neg_mul ρ hd) (TauCeti.integrable_exp_neg_mul νn hd), ← hF d hd,
        hint]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ c i < 0)]
      have : ∀ i ∈ Finset.univ.filter (fun i ↦ c i < 0),
          (ENNReal.ofReal (-c i)).toReal * Real.exp (-(d * (r i : ℝ))) =
            -(c i * Real.exp (-(d * (r i : ℝ)))) := by
        intro i hi
        rw [ENNReal.toReal_ofReal (by linarith [(Finset.mem_filter.mp hi).2])]
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
      ring
    have hrep2 : TauCeti.RepresentsLaplace νp
        (fun d ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ c i < 0),
          c i * Real.exp (-(d * (r i : ℝ)))) := by
      refine ⟨hfin_p, fun d hd ↦ ?_⟩
      beta_reduce
      rw [TauCeti.laplaceTransform, hint]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ENNReal.toReal_ofReal (not_lt.mp (Finset.mem_filter.mp hi).2)]
    have heq := hrep1.unique hrep2
    have hat := congrArg (fun ν : Measure ℝ≥0 ↦ ν {r j}) heq
    simp only [νn, νp, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)] at hat
    have hdir : ∀ i, ({r j} : Set ℝ≥0).indicator 1 (r i) = if i = j then (1 : ℝ≥0∞) else 0 := by
      intro i
      by_cases h : i = j
      · simp [h]
      · simp [h, hr.ne h]
    simp only [hdir, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and, hj, ite_true, not_true_eq_false, ite_false] at hat
    have hpos : 0 < ENNReal.ofReal (-c j) := ENNReal.ofReal_pos.mpr (by linarith)
    have : ENNReal.ofReal (-c j) ≤ ρ {r j} + ENNReal.ofReal (-c j) := le_add_self
    rw [hat] at this
    exact absurd (le_antisymm this zero_le) hpos.ne'
  · intro hc
    refine ⟨∑ i, ENNReal.ofReal (c i) • Measure.dirac (r i), ?_, fun d _ ↦ ?_⟩
    · constructor
      simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
    · rw [integral_finsetSum_measure]
      · simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
          ENNReal.toReal_ofReal (hc _)]
      · intro i _
        exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

end
end MindFormal.A764RetentionMonotone
