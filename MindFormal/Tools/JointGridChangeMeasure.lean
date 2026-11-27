import MindFormal.Tools.ItoExponential
import MindFormal.Tools.Moments
set_option linter.style.header false

/-! Equivalent change of measure for joint predictable step loadings. The loading at a grid
time may depend on the entire entering information. This finite-grid density construction and
its second-moment price are ingredients of Girsanov, not a continuous-integrand Girsanov theorem.
-/

namespace MindFormal.BrownianFiltration
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- A joint stochastic-exponential tilt through the first n grid cells. -/
def gridTilt (μ : Measure Ω) (B : J → ℝ≥0 → Ω → ℝ)
    (g : ℕ → ℝ≥0) (ζ : ℕ → Ω → J → ℝ) (l : ℝ) (n : ℕ) : Measure Ω :=
  μ.withDensity (fun ω ↦ ENNReal.ofReal (gridExp B g ζ l n ω))

/-- The finite-grid tilt is a probability measure. Predictable step values need not have a
deterministic bound for this finite-step normalization. -/
theorem gridTilt_isProbabilityMeasure [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {g : ℕ → ℝ≥0} (hg : Monotone g)
    {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i)) (l : ℝ) (n : ℕ) :
    IsProbabilityMeasure (gridTilt μ B g ζ l n) := by
  constructor
  rw [gridTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hB.lintegral_gridExp hg hζ l n

/-- Strict positivity of the finite real exponential gives equivalence in both directions. -/
theorem gridTilt_equivalent
    (hB : BrownianFiltration μ ℱ B) {g : ℕ → ℝ≥0} (hg : Monotone g)
    {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i)) (l : ℝ) (n : ℕ) :
    gridTilt μ B g ζ l n ≪ μ ∧ μ ≪ gridTilt μ B g ζ l n := by
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous' ?_ ?_⟩
  · exact ((measurable_gridExp hB hg hζ l n).mono (ℱ.le _) le_rfl).ennreal_ofReal.aemeasurable
  · exact Eventually.of_forall fun ω ↦ (ENNReal.ofReal_pos.mpr (gridExp_pos B g ζ l n ω)).ne'

/-- All events have positive measure under the tilt exactly when they do originally.
In particular continuous-path and simultaneous good-event properties survive the change. -/
theorem gridTilt_pos_iff
    (hB : BrownianFiltration μ ℱ B) {g : ℕ → ℝ≥0} (hg : Monotone g)
    {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i))
    (l : ℝ) (n : ℕ) (A : Set Ω) :
    0 < gridTilt μ B g ζ l n A ↔ 0 < μ A := by
  have h := gridTilt_equivalent hB hg hζ l n
  exact ⟨fun hp ↦ pos_iff_ne_zero.mpr (fun hz ↦ hp.ne' (h.1 hz)),
    fun hp ↦ pos_iff_ne_zero.mpr (fun hz ↦ hp.ne' (h.2 hz))⟩

omit mΩ in
theorem gridExp_sq (g : ℕ → ℝ≥0) (ζ : ℕ → Ω → J → ℝ) (l : ℝ) (n : ℕ) (ω : Ω) :
    gridExp B g ζ l n ω ^ 2 =
      gridExp B g ζ (2 * l) n ω * Real.exp (l ^ 2 * gridBracket g ζ n ω) := by
  simp only [gridExp, pow_two, ← Real.exp_add]
  congr 1
  ring

/-- The exact joint likelihood-ratio second-moment upper bound under an energy bound V.
This is the exponential price used in translated-tube estimates after the changed path law
has been identified. The required energy is the sum across all sources. -/
theorem integral_gridExp_sq_le [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {g : ℕ → ℝ≥0} (hg : Monotone g)
    {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i))
    (l : ℝ) (n : ℕ) {V : ℝ} (hV : ∀ᵐ ω ∂μ, gridBracket g ζ n ω ≤ V) :
    (∫ ω, gridExp B g ζ l n ω ^ 2 ∂μ) ≤ Real.exp (l ^ 2 * V) := by
  have hmean : (∫ ω, gridExp B g ζ (2 * l) n ω ∂μ) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (gridExp_pos B g ζ (2 * l) n ω).le)
      (integrable_gridExp hB hg hζ (2 * l) n).aestronglyMeasurable,
      lintegral_gridExp hB hg hζ]
    simp
  calc
    _ ≤ ∫ ω, gridExp B g ζ (2 * l) n ω * Real.exp (l ^ 2 * V) ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((integrable_gridExp hB hg hζ (2 * l) n).mul_const _)
      filter_upwards [hV] with ω hω
      rw [gridExp_sq]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (sq_nonneg l)))
        (gridExp_pos B g ζ (2 * l) n ω).le
    _ = _ := by rw [integral_mul_const, hmean, one_mul]

theorem memLp_gridExp_two [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {g : ℕ → ℝ≥0} (hg : Monotone g)
    {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i))
    (l : ℝ) (n : ℕ) {V : ℝ} (hV : ∀ᵐ ω ∂μ, gridBracket g ζ n ω ≤ V) :
    MemLp (gridExp B g ζ l n) 2 μ := by
  have hm : AEStronglyMeasurable (gridExp B g ζ l n) μ :=
    ((measurable_gridExp hB hg hζ l n).mono (ℱ.le _) le_rfl).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply ((integrable_gridExp hB hg hζ (2 * l) n).mul_const
    (Real.exp (l ^ 2 * V))).mono_nonneg (hm.pow 2)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [hV] with ω hω
  change gridExp B g ζ l n ω ^ 2 ≤ _
  rw [gridExp_sq]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (sq_nonneg l)))
    (gridExp_pos B g ζ (2 * l) n ω).le

/-- Quantitative event transfer: the original chance is at least the squared tilted chance
divided by exp(l²V). No positivity premise on the event is hidden in the density construction. -/
theorem gridTilt_event_price [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {g : ℕ → ℝ≥0} (hg : Monotone g)
    {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i))
    (l : ℝ) (n : ℕ) {V : ℝ} (hV : ∀ᵐ ω ∂μ, gridBracket g ζ n ω ≤ V)
    {A : Set Ω} (hA : MeasurableSet A) :
    (gridTilt μ B g ζ l n).real A ^ 2 ≤ Real.exp (l ^ 2 * V) * μ.real A := by
  have hs : (∫ ω, gridExp B g ζ l n ω ^ 2 ∂μ) ≤
      (Real.sqrt (Real.exp (l ^ 2 * V))) ^ 2 := by
    rw [Real.sq_sqrt (Real.exp_pos _).le]
    exact integral_gridExp_sq_le hB hg hζ l n hV
  have hb := MindFormal.live_second_moment_tail μ A (gridExp B g ζ l n)
    (fun ω ↦ (gridExp_pos B g ζ l n ω).le) (memLp_gridExp_two hB hg hζ l n hV)
    (Real.sqrt_nonneg _) hs (le_refl (μ.real A))
  have he : (gridTilt μ B g ζ l n).real A = ∫ ω in A, gridExp B g ζ l n ω ∂μ := by
    rw [Measure.real, gridTilt, withDensity_apply _ hA]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (gridExp_pos B g ζ l n ω).le)
      (integrable_gridExp hB hg hζ l n).integrableOn.aestronglyMeasurable).symm
  rw [← he] at hb
  have hsq := Real.sq_sqrt (Real.exp_pos (l ^ 2 * V)).le
  have hmass := Real.sq_sqrt (measureReal_nonneg (μ := μ) (s := A))
  have hn : 0 ≤ (gridTilt μ B g ζ l n).real A := measureReal_nonneg
  nlinarith [sq_nonneg (Real.sqrt (Real.exp (l ^ 2 * V)) * Real.sqrt (μ.real A) -
    (gridTilt μ B g ζ l n).real A),
    mul_nonneg (Real.sqrt_nonneg (Real.exp (l ^ 2 * V))) (Real.sqrt_nonneg (μ.real A))]

/-- Under the joint next-cell tilt, the corrected increment has the centered Gaussian
exponential identity against every nonnegative entering-information weight. The step loading
may depend on all sources. This is the actual drift-correction calculation on the grid. -/
theorem lintegral_gridTilt_corrected_exp [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {g : ℕ → ℝ≥0} (hg : Monotone g)
    {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i))
    (l : ℝ) (n : ℕ) (a : J → ℝ) {w : Ω → ℝ≥0∞}
    (hw : Measurable[ℱ (g n)] w) :
    (∫⁻ ω, w ω * ENNReal.ofReal (Real.exp
      (∑ j, a j * (incr B (g n) (g (n+1)) ω j -
          l * ζ n ω j * ((g (n+1) : ℝ) - g n)) -
        ((g (n+1) : ℝ) - g n) * (∑ j, a j ^ 2) / 2))
      ∂gridTilt μ B g ζ l (n+1)) = ∫⁻ ω, w ω ∂gridTilt μ B g ζ l n := by
  have hZ (k : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal (gridExp B g ζ l k ω)) :=
    ((measurable_gridExp hB hg hζ l k).mono (ℱ.le _) le_rfl).ennreal_ofReal
  have hw0 := hw.mono (ℱ.le _) le_rfl
  have hθ := (hζ n).mono (ℱ.le _) le_rfl
  have hΔ := hB.measurable_incr (g n) (g (n+1))
  have htest : Measurable (fun ω ↦ w ω * ENNReal.ofReal (Real.exp
      (∑ j, a j * (incr B (g n) (g (n+1)) ω j -
          l * ζ n ω j * ((g (n+1) : ℝ) - g n)) -
        ((g (n+1) : ℝ) - g n) * (∑ j, a j ^ 2) / 2))) := by fun_prop
  rw [gridTilt, lintegral_withDensity_eq_lintegral_mul μ (hZ _) htest,
    gridTilt, lintegral_withDensity_eq_lintegral_mul μ (hZ _) hw0]
  have hwZ : Measurable[ℱ (g n)]
      (fun ω ↦ ENNReal.ofReal (gridExp B g ζ l n ω) * w ω) :=
    (measurable_gridExp hB hg hζ l n).ennreal_ofReal.mul hw
  have hθ' : Measurable[ℱ (g n)] (fun ω j ↦ l * ζ n ω j + a j) := by
    let : MeasurableSpace Ω := ℱ (g n)
    apply Measurable.of_eval
    intro j
    exact (measurable_const.mul ((measurable_pi_apply j).comp (hζ n))).add measurable_const
  simp only [Pi.mul_apply]
  rw [← hB.lintegral_mul_exp_incr (hg (Nat.le_succ n)) hwZ hθ']
  apply lintegral_congr
  intro ω
  rw [gridExp_succ, ENNReal.ofReal_mul (gridExp_pos B g ζ l n ω).le]
  calc
    _ = (ENNReal.ofReal (gridExp B g ζ l n ω) * w ω) *
        ENNReal.ofReal (Real.exp _ * Real.exp _) := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      ac_rfl
    _ = _ := by
      congr 2
      rw [← Real.exp_add]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring


end
end MindFormal.BrownianFiltration
