import Mathlib

set_option linter.style.header false

/-! Probability and measurable-identification tools. All laws refer to the
declared whole record; no independence between its coordinates is required. -/
namespace MindFormal.CompanionObservation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]

/-- The final measurable structure is an explicit instrument condition.
It is not inferred from set-theoretic equality of record-law fibers. -/
theorem measurable_recovery_iff {M L V : Type*}
    [MeasurableSpace M] [MeasurableSpace L] [MeasurableSpace V]
    (observe : M → L) (onto : Function.Surjective observe)
    (quotient_measurable : ∀ s : Set L,
      MeasurableSet (observe ⁻¹' s) → MeasurableSet s)
    (quantity : M → V) (hq : Measurable quantity) :
    (∃ recover : L → V, Measurable recover ∧
      ∀ m, recover (observe m) = quantity m) ↔
      ∀ m m', observe m = observe m' → quantity m = quantity m' := by
  classical
  constructor
  · rintro ⟨recover, _, hr⟩ m m' h
    rw [← hr m, ← hr m', h]
  · intro hf
    let rep : L → M := fun l ↦ Classical.choose (onto l)
    have hrep : ∀ l, observe (rep l) = l := fun l ↦ Classical.choose_spec (onto l)
    let recover : L → V := quantity ∘ rep
    have hr (m : M) : recover (observe m) = quantity m :=
      hf _ m (hrep (observe m))
    refine ⟨recover, ?_, hr⟩
    intro s hs
    apply quotient_measurable
    have he : observe ⁻¹' (recover ⁻¹' s) = quantity ⁻¹' s := by
      ext m
      simp only [mem_preimage, hr]
    rw [he]
    exact hq hs

/-- Equality of the retained law is preserved by every continuation
kernel and every subsequent measurable read, including whole path reads. -/
theorem erased_kernel {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : Kernel X Y) (read : Y → Z) (μ ν : Measure X) (h : μ = ν) :
    (κ ∘ₘ μ).map read = (κ ∘ₘ ν).map read := by rw [h]

theorem integrable_finite_max (μ : Measure Ω) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (X : ι → Ω → ℝ) (hi : ∀ i ∈ s, Integrable (X i) μ) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ X i ω)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases hne : s.Nonempty
    · have hmax : (fun ω ↦ (insert a s).sup' hs (fun i ↦ X i ω)) =
          (X a ⊔ fun ω ↦ s.sup' hne (fun i ↦ X i ω)) := by
        funext ω
        exact Finset.sup'_insert hne _
      rw [hmax]
      exact (hi a (Finset.mem_insert_self a s)).sup
        (ih hne (fun i h ↦ hi i (Finset.mem_insert_of_mem h)))
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst s
      simpa using hi a (Finset.mem_singleton_self a)

theorem finite_max_expectation (μ : Measure Ω) {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (X : ι → Ω → ℝ)
    (hi : ∀ i ∈ s, Integrable (X i) μ) :
    s.sup' hs (fun i ↦ ∫ ω, X i ω ∂μ) ≤
      ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂μ := by
  have hm := integrable_finite_max μ s hs X hi
  apply Finset.sup'_le
  intro i his
  exact integral_mono (hi i his) hm (fun ω ↦ Finset.le_sup' (fun j ↦ X j ω) his)

/-- A positive two-point denominator already disproves commuting ratios
with expectation. The joint distribution is completely specified. -/
theorem ratio_counterexample :
    ∃ (μ : Measure Bool) (A B : Bool → ℝ), IsProbabilityMeasure μ ∧
      (∀ b, A b = 1 ∧ 0 < B b) ∧
      (∫ b, A b / B b ∂μ) = 3 / 4 ∧
      (∫ b, A b ∂μ) / (∫ b, B b ∂μ) = 2 / 3 := by
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  let μ : Measure Bool := c • Measure.dirac false + c • Measure.dirac true
  have hp : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have average (f : Bool → ℝ) : (∫ b, f b ∂μ) = (f false + f true) / 2 := by
    have hi (b : Bool) : Integrable f (c • Measure.dirac b) := by
      exact (integrable_dirac (by finiteness)).smul_measure (by simp [c])
    rw [integral_add_measure (hi false) (hi true)]
    simp [integral_smul_measure, c]
    ring
  refine ⟨μ, fun _ ↦ 1, fun b ↦ if b then 2 else 1, hp, ?_, ?_, ?_⟩
  · intro b
    cases b <;> norm_num
  · rw [average]
    norm_num
  · rw [average, average]
    norm_num

theorem lipschitz_joint_bound {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : ℝ≥0} (f : X → Y) (hf : LipschitzWith K f)
    (x y : X) : dist (f x) (f y) ≤ K * dist x y := hf.dist_le_mul x y

/-- Bounded-test total variation, normalized to lie in [0,1] on laws. -/
def tvTests (μ ν : Measure R) : Set ℝ :=
  {r | ∃ f : R → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
    r = |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|}

def recordTV (μ ν : Measure R) : ℝ := sSup (tvTests μ ν)

theorem test_integrable (μ : Measure R) [IsProbabilityMeasure μ]
    {f : R → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Integrable f μ := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2

theorem tv_test_bound (μ ν : Measure R) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : R → ℝ} (hf : Measurable f)
    (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ recordTV μ ν := by
  have bdd : BddAbove (tvTests μ ν) := by
    refine ⟨1, ?_⟩
    rintro r ⟨g, hg, hgb, rfl⟩
    have hμ : (∫ x, g x ∂μ) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨integral_nonneg (fun x ↦ (hgb x).1), ?_⟩
      simpa using integral_mono (test_integrable μ hg hgb) (integrable_const (1 : ℝ))
        (fun x ↦ (hgb x).2)
    have hν : (∫ x, g x ∂ν) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨integral_nonneg (fun x ↦ (hgb x).1), ?_⟩
      simpa using integral_mono (test_integrable ν hg hgb) (integrable_const (1 : ℝ))
        (fun x ↦ (hgb x).2)
    exact abs_le.mpr ⟨by linarith [hμ.1, hν.2], by linarith [hμ.2, hν.1]⟩
  exact le_csSup bdd ⟨f, hf, hb, rfl⟩

theorem coupling_tv_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → R) (hX : Measurable X) (hY : Measurable Y)
    (hD : MeasurableSet {ω | X ω ≠ Y ω}) :
    recordTV (μ.map X) (μ.map Y) ≤ μ.real {ω | X ω ≠ Y ω} := by
  apply csSup_le (show (tvTests (μ.map X) (μ.map Y)).Nonempty from
    ⟨0, 0, measurable_const, fun _ ↦ by simp, by simp⟩)
  rintro _ ⟨f, hf, hb, rfl⟩
  rw [integral_map hX.aemeasurable hf.aestronglyMeasurable,
    integral_map hY.aemeasurable hf.aestronglyMeasurable]
  have hXi : Integrable (fun ω ↦ f (X ω)) μ :=
    test_integrable μ (hf.comp hX) (fun ω ↦ hb (X ω))
  have hYi : Integrable (fun ω ↦ f (Y ω)) μ :=
    test_integrable μ (hf.comp hY) (fun ω ↦ hb (Y ω))
  rw [← integral_sub hXi hYi]
  apply abs_integral_le_integral_abs.trans
  have hI : Integrable ({ω | X ω ≠ Y ω}.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator hD
  have ha := (test_integrable μ (hf.comp hX) (fun ω ↦ hb (X ω))).sub
    (test_integrable μ (hf.comp hY) (fun ω ↦ hb (Y ω)))
  calc
    (∫ ω, |f (X ω) - f (Y ω)| ∂μ) ≤
        ∫ ω, {ω | X ω ≠ Y ω}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
      apply integral_mono ha.abs hI
      intro ω
      change |f (X ω) - f (Y ω)| ≤ _
      by_cases h : X ω = Y ω
      · simp [h]
      · simp only [Set.indicator_of_mem (show ω ∈ {ω | X ω ≠ Y ω} from h)]
        exact abs_le.mpr ⟨by linarith [(hb (X ω)).1, (hb (Y ω)).2],
          by linarith [(hb (X ω)).2, (hb (Y ω)).1]⟩
    _ = μ.real {ω | X ω ≠ Y ω} := by
      rw [integral_indicator hD, setIntegral_const, smul_eq_mul, mul_one]

/-- Randomized tests are included: f is the probability of answering 1. -/
def equalPriorError (μ ν : Measure R) (f : R → ℝ) : ℝ :=
  ((∫ x, f x ∂μ) + (∫ x, 1 - f x ∂ν)) / 2

theorem testing_error_bound (μ ν : Measure R) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ} (htv : recordTV μ ν ≤ ε)
    (f : R → ℝ) (hf : Measurable f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    (1 - ε) / 2 ≤ equalPriorError μ ν f := by
  have ht := (abs_le.mp ((tv_test_bound μ ν hf hb).trans htv)).1
  rw [equalPriorError, integral_sub (integrable_const 1) (test_integrable ν hf hb)]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul]
  linarith

/-- Along a rare-opportunity family every fixed positive claimed
advantage over chance fails at some family member. -/
theorem no_uniform_test (μ : Measure R) [IsProbabilityMeasure μ]
    (ν : ℕ → Measure R) [∀ n, IsProbabilityMeasure (ν n)]
    (ε : ℕ → ℝ) (htv : ∀ n, recordTV μ (ν n) ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (advantage : ℝ) (ha : 0 < advantage) :
    ∃ n, ∀ f : R → ℝ, Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      1 / 2 - advantage < equalPriorError μ (ν n) f := by
  obtain ⟨n, hn⟩ := (hε.eventually (gt_mem_nhds (show 0 < 2 * advantage by linarith))).exists
  refine ⟨n, fun f hf hb ↦ ?_⟩
  have h := testing_error_bound μ (ν n) (htv n) f hf hb
  linarith

/-- Extended nonnegative risk includes estimators with infinite risk. -/
def squaredRisk (μ : Measure R) (a : ℝ) (estimate : R → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((estimate x - a) ^ 2) ∂μ

theorem two_point_risk (μ : Measure R) [IsProbabilityMeasure μ]
    (estimate : R → ℝ) (he : Measurable estimate) (a b : ℝ) :
    ENNReal.ofReal ((a - b) ^ 2 / 4) ≤
      max (squaredRisk μ a estimate) (squaredRisk μ b estimate) := by
  have hp (x : R) : (a - b) ^ 2 / 2 ≤
      (estimate x - a) ^ 2 + (estimate x - b) ^ 2 := by
    nlinarith [sq_nonneg (estimate x - (a + b) / 2)]
  have hm : (∫⁻ _ : R, ENNReal.ofReal ((a - b) ^ 2 / 2) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal ((estimate x - a) ^ 2 + (estimate x - b) ^ 2) ∂μ :=
    lintegral_mono (fun x ↦ ENNReal.ofReal_le_ofReal (hp x))
  have hsum : ENNReal.ofReal ((a - b) ^ 2 / 2) ≤
      squaredRisk μ a estimate + squaredRisk μ b estimate := by
    simpa only [lintegral_const, measure_univ, mul_one, squaredRisk,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      lintegral_add_left ((he.sub_const a).pow_const 2).ennreal_ofReal] using hm
  have hmax : squaredRisk μ a estimate + squaredRisk μ b estimate ≤
      2 * max (squaredRisk μ a estimate) (squaredRisk μ b estimate) := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hc : ENNReal.ofReal ((a - b) ^ 2 / 2) =
      2 * ENNReal.ofReal ((a - b) ^ 2 / 4) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [hc] at hsum
  have h : (2⁻¹ : ℝ≥0∞) * (2 * ENNReal.ofReal ((a - b) ^ 2 / 4)) ≤
      2⁻¹ * (2 * max (squaredRisk μ a estimate) (squaredRisk μ b estimate)) := by
    exact mul_le_mul_of_nonneg_left (hsum.trans hmax) (by positivity)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using h

end
end MindFormal.CompanionObservation
