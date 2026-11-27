import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Probability.Moments.MGFAnalytic
set_option linter.style.header false

/-! The exact spectral test for a finite constant-coefficient linear read.

A finite constant-coefficient linear system `Y' = A Y` read linearly,
`F(d) = c ⬝ Y(d)`, is a positive exponential mixture over delay exactly when
`F(d) = ∑_{z ∈ S} w_z e^{-z d}` with every `z ∈ S` a nonnegative real decay rate
whose negative is an eigenvalue of `A` and every weight `w_z ≥ 0`: its observable
poles are nonnegative real decay rates, its residues nonnegative and it has no
surviving Jordan polynomial `dᵏ e^{-zd}`. Modes of `A` that the read cancels
(complex, defective or growing ones) do not count. The representing measure is
then the finite atomic `∑ w_z δ_z`, and it is unique.

The proof derives the poles, it does not assume them: by Cayley–Hamilton the
characteristic polynomial `p` of `A` annihilates the read, `p(∂_d) F = 0`; a
positive mixture has `∂_dᵏ F(d) = ∫ (-z)ᵏ e^{-zd} dρ`, so
`∫ p(-z)² e^{-zd} dρ(z) = 0`, and `ρ` is carried by the finitely many roots of
`p(-z)`. -/

namespace MindFormal.A764RetentionMonotone
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Polynomial
open scoped NNReal ENNReal ContDiff

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- The derivative of a linear read of a trajectory of `Y' = A Y`. -/
theorem linearRead_hasDerivAt (A : Matrix m m ℝ) (c : m → ℝ) {Y : ℝ → m → ℝ}
    (hY : ∀ d, HasDerivAt Y (A.mulVec (Y d)) d) (M : Matrix m m ℝ) (d : ℝ) :
    HasDerivAt (fun d ↦ c ⬝ᵥ (M.mulVec (Y d))) (c ⬝ᵥ ((M * A).mulVec (Y d))) d := by
  have hcomp : ∀ i, HasDerivAt (fun d ↦ Y d i) (A.mulVec (Y d) i) d :=
    fun i ↦ (hasDerivAt_pi.mp (hY d)) i
  have hrw : ∀ v : m → ℝ, c ⬝ᵥ (M.mulVec v) = ∑ i, (Matrix.vecMul c M) i * v i := by
    intro v
    rw [Matrix.dotProduct_mulVec]
    rfl
  simp only [hrw, ← Matrix.mulVec_mulVec]
  exact HasDerivAt.fun_sum fun i _ ↦ (hcomp i).const_mul _

theorem linearRead_iteratedDeriv (A : Matrix m m ℝ) (c : m → ℝ) {Y : ℝ → m → ℝ}
    (hY : ∀ d, HasDerivAt Y (A.mulVec (Y d)) d) (k : ℕ) :
    iteratedDeriv k (fun d ↦ c ⬝ᵥ Y d) = fun d ↦ c ⬝ᵥ ((A ^ k).mulVec (Y d)) := by
  induction k with
  | zero => funext d; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext d
    rw [(linearRead_hasDerivAt A c hY (A ^ k) d).deriv, pow_succ]

theorem interior_mem {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ] {d : ℝ} (hd : 0 < d) :
    d ∈ interior (integrableExpSet (fun z : ℝ≥0 ↦ -(z : ℝ)) ρ) := by
  have hsub : Ioi (0 : ℝ) ⊆ integrableExpSet (fun z : ℝ≥0 ↦ -(z : ℝ)) ρ := fun t ht ↦ by
    have := TauCeti.integrable_exp_neg_mul ρ (le_of_lt ht)
    simpa only [integrableExpSet, Set.mem_ofPred_eq, mul_neg] using this
  exact interior_mono hsub (by rw [interior_Ioi]; exact hd)

/-- The moment form of a positive mixture's derivatives at positive delays. -/
theorem mixture_iteratedDeriv {F : ℝ → ℝ} {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ]
    (hF : ∀ d : ℝ, 0 ≤ d → F d = ∫ z, Real.exp (-(d * (z : ℝ))) ∂ρ) (k : ℕ) {d : ℝ}
    (hd : 0 < d) :
    iteratedDeriv k F d = ∫ z, (-(z : ℝ)) ^ k * Real.exp (d * (-(z : ℝ))) ∂ρ := by
  have hev : F =ᶠ[𝓝 d] mgf (fun z : ℝ≥0 ↦ -(z : ℝ)) ρ := by
    filter_upwards [Ioi_mem_nhds hd] with y hy
    rw [hF y (le_of_lt hy), mgf]
    simp only [mul_neg]
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_mgf (interior_mem hd)]

/-- For a positive mixture that is a linear read of `Y' = A Y`, every polynomial
`q` gives `∫ q(-z) e^{-zd} dρ = c ⬝ q(A) Y(d)` at positive delays. -/
theorem mixture_polynomial (A : Matrix m m ℝ) (c : m → ℝ) {Y : ℝ → m → ℝ}
    (hY : ∀ d, HasDerivAt Y (A.mulVec (Y d)) d) {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ]
    (hF : ∀ d : ℝ, 0 ≤ d → c ⬝ᵥ Y d = ∫ z, Real.exp (-(d * (z : ℝ))) ∂ρ) {d : ℝ} (hd : 0 < d)
    (q : ℝ[X]) :
    Integrable (fun z : ℝ≥0 ↦ q.eval (-(z : ℝ)) * Real.exp (d * (-(z : ℝ)))) ρ ∧
      ∫ z, q.eval (-(z : ℝ)) * Real.exp (d * (-(z : ℝ))) ∂ρ =
        c ⬝ᵥ ((aeval A q).mulVec (Y d)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · simp only [eval_add, add_mul]
      exact (hp.1.add hq.1 :)
    simp only [eval_add, add_mul, map_add, Matrix.add_mulVec, dotProduct_add]
    rw [integral_add hp.1 hq.1, hp.2, hq.2]
  | monomial k a =>
    have hint := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (interior_mem hd) k
      (μ := ρ)
    refine ⟨by simpa only [eval_monomial, mul_assoc] using hint.const_mul a, ?_⟩
    have hmom := mixture_iteratedDeriv hF k hd
    rw [linearRead_iteratedDeriv A c hY k] at hmom
    simp only [eval_monomial, mul_assoc, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [integral_const_mul, ← hmom]

/-- **A positive mixture read of a finite linear system is carried by its real
decay poles.** Its representing measure gives no mass to rates `z` with
`p(-z) ≠ 0`, `p` the characteristic polynomial of `A`. -/
theorem mixture_carried_by_poles (A : Matrix m m ℝ) (c : m → ℝ) {Y : ℝ → m → ℝ}
    (hY : ∀ d, HasDerivAt Y (A.mulVec (Y d)) d) {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ]
    (hF : ∀ d : ℝ, 0 ≤ d → c ⬝ᵥ Y d = ∫ z, Real.exp (-(d * (z : ℝ))) ∂ρ) :
    ∀ᵐ z : ℝ≥0 ∂ρ, A.charpoly.IsRoot (-(z : ℝ)) := by
  have h := mixture_polynomial A c hY hF one_pos (A.charpoly * A.charpoly)
  rw [map_mul, Matrix.aeval_self_charpoly, zero_mul, Matrix.zero_mulVec, dotProduct_zero] at h
  have hnn : 0 ≤ᵐ[ρ] fun z : ℝ≥0 ↦
      (A.charpoly * A.charpoly).eval (-(z : ℝ)) * Real.exp (1 * (-(z : ℝ))) :=
    .of_forall fun z ↦ by
      simp only [Pi.zero_apply, eval_mul]
      exact mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn h.1).mp h.2
  filter_upwards [hz] with z hz
  simp only [Pi.zero_apply, eval_mul, mul_eq_zero, Real.exp_ne_zero, or_false, or_self] at hz
  exact hz

/-- The nonnegative real decay rates `z` whose negative is an eigenvalue of `A`. -/
def decayPoles (A : Matrix m m ℝ) : Finset ℝ≥0 :=
  ((finite_setOfPred_isRoot A.charpoly_monic.ne_zero).preimage
    (f := fun z : ℝ≥0 ↦ -(z : ℝ)) (fun _ _ _ _ h ↦ NNReal.coe_injective (neg_inj.mp h))).toFinset

theorem mem_decayPoles {A : Matrix m m ℝ} {z : ℝ≥0} :
    z ∈ decayPoles A ↔ A.charpoly.IsRoot (-(z : ℝ)) := by
  simp [decayPoles]

/-- A measure carried by a finite set is the sum of its atoms there. -/
theorem measure_eq_sum_dirac {ρ : Measure ℝ≥0} (S : Finset ℝ≥0) (hS : ∀ᵐ z ∂ρ, z ∈ S) :
    ρ = ∑ z ∈ S, ρ {z} • Measure.dirac z := by
  classical
  ext T hT
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ hT, smul_eq_mul]
  have hnull : ρ (T \ ↑S) = 0 :=
    measure_mono_null (fun z hz ↦ hz.2) (ae_iff.mp hS)
  rw [← measure_inter_add_sdiff T S.measurableSet, hnull, add_zero]
  have hset : T ∩ ↑S = ↑(S.filter (· ∈ T)) := by
    ext z; simp [and_comm]
  rw [hset, ← sum_measure_singleton, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : z ∈ T <;> simp [hz]

theorem isFiniteMeasure_sum_dirac (S : Finset ℝ≥0) (w : ℝ≥0 → ℝ) :
    IsFiniteMeasure (∑ z ∈ S, ENNReal.ofReal (w z) • Measure.dirac z) := by
  constructor
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun z _ ↦ ENNReal.ofReal_lt_top

theorem integral_sum_dirac (S : Finset ℝ≥0) (w : ℝ≥0 → ℝ≥0∞) (hw : ∀ z, w z ≠ ⊤)
    (f : ℝ≥0 → ℝ) :
    ∫ z, f z ∂(∑ z ∈ S, w z • Measure.dirac z) = ∑ z ∈ S, (w z).toReal * f z := by
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  · intro z _
    exact (integrable_dirac (by finiteness)).smul_measure (hw z)

/-- **The exact test for a finite constant-coefficient linear read.** A linear read
`c ⬝ Y(d)` of a trajectory of `Y' = A Y` is a positive exponential mixture over
delay exactly when it is `∑ w_z e^{-zd}` over the nonnegative real decay rates `z`
with `-z` an eigenvalue of `A`, every residue `w_z ≥ 0`: real nonnegative decay
poles, nonnegative residues and no surviving Jordan polynomial; other modes of `A`
must cancel out of the read. -/
theorem linearRead_mixture_iff (A : Matrix m m ℝ) (c : m → ℝ) {Y : ℝ → m → ℝ}
    (hY : ∀ d, HasDerivAt Y (A.mulVec (Y d)) d) :
    (∃ ρ : Measure ℝ≥0, IsFiniteMeasure ρ ∧
        ∀ d : ℝ, 0 ≤ d → c ⬝ᵥ Y d = ∫ z, Real.exp (-(d * (z : ℝ))) ∂ρ) ↔
      ∃ w : ℝ≥0 → ℝ, (∀ z, 0 ≤ w z) ∧
        ∀ d : ℝ, 0 ≤ d → c ⬝ᵥ Y d = ∑ z ∈ decayPoles A, w z * Real.exp (-(d * (z : ℝ))) := by
  constructor
  · rintro ⟨ρ, hρ, hF⟩
    have hc := mixture_carried_by_poles A c hY hF
    have hS : ∀ᵐ z ∂ρ, z ∈ decayPoles A := by
      filter_upwards [hc] with z hz using mem_decayPoles.mpr hz
    refine ⟨fun z ↦ ρ.real {z}, fun z ↦ measureReal_nonneg, fun d hd ↦ ?_⟩
    rw [hF d hd]
    conv_lhs => rw [measure_eq_sum_dirac _ hS]
    rw [integral_sum_dirac _ _ (fun z ↦ measure_ne_top ρ _)]
    rfl
  · rintro ⟨w, hw, hF⟩
    refine ⟨∑ z ∈ decayPoles A, ENNReal.ofReal (w z) • Measure.dirac z,
      isFiniteMeasure_sum_dirac _ _, fun d hd ↦ ?_⟩
    rw [hF d hd, integral_sum_dirac _ _ (fun z ↦ ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hw _)]

/-- The same test in derivative form: the read is completely monotone on positive
delays exactly when it has nonnegative residues on real decay poles only. -/
theorem linearRead_completelyMonotone_iff (A : Matrix m m ℝ) (c : m → ℝ) {Y : ℝ → m → ℝ}
    (hY : ∀ d, HasDerivAt Y (A.mulVec (Y d)) d) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun d ↦ c ⬝ᵥ Y d) ↔
      ∃ w : ℝ≥0 → ℝ, (∀ z, 0 ≤ w z) ∧
        ∀ d : ℝ, 0 ≤ d → c ⬝ᵥ Y d = ∑ z ∈ decayPoles A, w z * Real.exp (-(d * (z : ℝ))) := by
  rw [← linearRead_mixture_iff A c hY]
  have hcont : ContinuousOn (fun d ↦ c ⬝ᵥ Y d) (Ici 0) := fun d _ ↦
    (linearRead_hasDerivAt A c hY 1 d |>.continuousAt.continuousWithinAt).congr
      (fun y _ ↦ by simp) (by simp)
  have h := TauCeti.hausdorff_bernstein_widder (fun d ↦ c ⬝ᵥ Y d)
  simp only [TauCeti.RepresentsLaplace, TauCeti.laplaceTransform,
    TauCeti.IsContinuousCompletelyMonotoneOnIoi, hcont, true_and] at h
  exact h

/-- **The residues are the read's own.** A positive mixture linear read has a
unique representing measure, the atoms at its real decay poles; any nonnegative
pole expansion of the read has exactly these atoms as residues. -/
theorem linearRead_residues (A : Matrix m m ℝ) (c : m → ℝ) {Y : ℝ → m → ℝ}
    (hY : ∀ d, HasDerivAt Y (A.mulVec (Y d)) d) {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ]
    (hF : ∀ d : ℝ, 0 ≤ d → c ⬝ᵥ Y d = ∫ z, Real.exp (-(d * (z : ℝ))) ∂ρ)
    {w : ℝ≥0 → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hsum : ∀ d : ℝ, 0 ≤ d → c ⬝ᵥ Y d = ∑ z ∈ decayPoles A, w z * Real.exp (-(d * (z : ℝ)))) :
    ρ = ∑ z ∈ decayPoles A, ρ {z} • Measure.dirac z ∧
      ∀ z ∈ decayPoles A, w z = ρ.real {z} := by
  have hc := mixture_carried_by_poles A c hY hF
  have hS : ∀ᵐ z ∂ρ, z ∈ decayPoles A := by
    filter_upwards [hc] with z hz using mem_decayPoles.mpr hz
  refine ⟨measure_eq_sum_dirac _ hS, fun z hz ↦ ?_⟩
  set ν := ∑ z ∈ decayPoles A, ENNReal.ofReal (w z) • Measure.dirac z
  have hν : TauCeti.RepresentsLaplace ν (fun d ↦ c ⬝ᵥ Y d) := by
    refine ⟨isFiniteMeasure_sum_dirac _ _, fun d hd ↦ ?_⟩
    beta_reduce
    rw [hsum d hd, TauCeti.laplaceTransform,
      integral_sum_dirac _ _ (fun z ↦ ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hw _)]
  have hρ : TauCeti.RepresentsLaplace ρ (fun d ↦ c ⬝ᵥ Y d) := ⟨inferInstance, hF⟩
  rw [hρ.unique hν]
  simp only [ν, measureReal_def, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single z]
  · simp [ENNReal.toReal_ofReal (hw z)]
  · intro b _ hb
    simp [Measure.dirac_apply' _ (measurableSet_singleton z), hb]
  · intro h; exact absurd hz h

end
end MindFormal.A764RetentionMonotone
