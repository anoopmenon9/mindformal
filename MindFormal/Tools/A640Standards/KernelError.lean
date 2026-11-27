import MindFormal.Tools.A617Market.Information
import Mathlib.Probability.ConditionalProbability

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards.KernelError
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Market Page
open scoped ENNReal NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem real_le_one (P : Measure Y) [IsProbabilityMeasure P] (s : Set Y) : P.real s ≤ 1 := by
  simpa only [measureReal_def,ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := s))

theorem tv_le_one (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    totalVariation P Q ≤ 1 := by
  rw [(totalVariation_attained P Q).1]
  linarith [real_le_one Q (densityDecision P Q),
    show 0 ≤ P.real (densityDecision P Q) from measureReal_nonneg]

theorem bounded_integrable (P : Measure X) [IsProbabilityMeasure P]
    (f : X → ℝ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall
    (fun x ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg (h0 x)] using h1 x))

/-- Equal total mass removes the common offset of a bounded test. -/
theorem oscillation (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : X → ℝ) (hf : Measurable f) {l r : ℝ} (hr : 0 ≤ r)
    (bounds : ∀ x, l ≤ f x ∧ f x ≤ l + r) :
    |(∫ x, f x ∂P)-(∫ x, f x ∂Q)| ≤ r*totalVariation P Q := by
  by_cases hz : r=0
  · have he : f=fun _ ↦ l := funext (fun x ↦ le_antisymm
      (by simpa [hz] using (bounds x).2) (bounds x).1)
    simp [he,hz]
  · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    let g := fun x ↦ (f x-l)/r
    have hg : Measurable g := (hf.sub_const l).div_const r
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (sub_nonneg.mpr (bounds x).1) hp.le
    have hg1 : ∀ x, g x ≤ 1 := fun x ↦ (div_le_one hp).mpr (by linarith [(bounds x).2])
    have he : f=fun x ↦ r*g x+l := by
      funext x
      dsimp [g]
      field_simp
      ring
    have hiP := bounded_integrable P g hg hg0 hg1
    have hiQ := bounded_integrable Q g hg hg0 hg1
    rw [he,integral_add (hiP.const_mul r) (integrable_const l),
      integral_add (hiQ.const_mul r) (integrable_const l),integral_const_mul,integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul]
    rw [show r*(∫ x, g x ∂P)+l-(r*(∫ x, g x ∂Q)+l)=
      r*((∫ x, g x ∂P)-(∫ x, g x ∂Q)) by ring,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (test_abs_difference_le P Q g hg hg0 hg1) hr

/-- Uniform one-step minorization contracts TV by precisely 1-epsilon,
including the complete-refresh endpoint epsilon=1. -/
theorem minorized_contraction (K : Kernel X X) [IsMarkovKernel K]
    (ν : Measure X) [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (minor : ∀ x, ENNReal.ofReal ε • ν ≤ K x)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    totalVariation (K ∘ₘ P) (K ∘ₘ Q) ≤ (1-ε)*totalVariation P Q := by
  let s := densityDecision (K ∘ₘ P) (K ∘ₘ Q)
  have hs := densityDecision_measurable (K ∘ₘ P) (K ∘ₘ Q)
  have lower (x : X) (t : Set X) : ε*ν.real t ≤ (K x).real t := by
    have h := ENNReal.toReal_mono (measure_ne_top (K x) t) (minor x t)
    simpa only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hε,measureReal_def] using h
  have hb (x : X) : ε*ν.real s ≤ (K x).real s ∧
      (K x).real s ≤ ε*ν.real s+(1-ε) := by
    refine ⟨lower x s,?_⟩
    have hc := lower x sᶜ
    have hn := probReal_add_probReal_compl (μ := ν) hs
    have hk := probReal_add_probReal_compl (μ := K x) hs
    nlinarith
  have ho := oscillation P Q (fun x ↦ (K x).real s)
    (K.measurable_coe hs).ennreal_toReal (sub_nonneg.mpr hε1) hb
  rw [(totalVariation_attained (K ∘ₘ P) (K ∘ₘ Q)).1,
    channel_event P K hs,channel_event Q K hs]
  exact (le_abs_self _).trans (by simpa only [abs_sub_comm] using ho)

/-- Averaging a uniform row error introduces no independence premise. -/
theorem row_error (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (P : Measure X) [IsProbabilityMeasure P] {δ : ℝ}
    (rows : ∀ x, totalVariation (K x) (L x) ≤ δ) :
    totalVariation (K ∘ₘ P) (L ∘ₘ P) ≤ δ := by
  let s := densityDecision (K ∘ₘ P) (L ∘ₘ P)
  have hs := densityDecision_measurable (K ∘ₘ P) (L ∘ₘ P)
  have hiK := bounded_integrable P (fun x ↦ (K x).real s)
    (K.measurable_coe hs).ennreal_toReal (fun _ ↦ measureReal_nonneg) (fun x ↦ real_le_one _ _)
  have hiL := bounded_integrable P (fun x ↦ (L x).real s)
    (L.measurable_coe hs).ennreal_toReal (fun _ ↦ measureReal_nonneg) (fun x ↦ real_le_one _ _)
  have hb : ∀ x, ‖(K x).real s-(L x).real s‖ ≤ δ := fun x ↦
    ((totalVariation_attained (K x) (L x)).2 s hs).trans (rows x)
  have hn := norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall hb)
  rw [integral_sub hiK hiL] at hn
  rw [(totalVariation_attained (K ∘ₘ P) (L ∘ₘ P)).1,
    channel_event P K hs,channel_event P L hs]
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs,abs_sub_comm,probReal_univ,mul_one] using hn)

/-- Subtract both invariant equations, then contract with the reference
kernel. Invariant existence is the printed hold, never inferred from a tube. -/
theorem invariant_error (K L : Kernel X X) [IsMarkovKernel K] [IsMarkovKernel L]
    (P Q ν : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure ν] {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (minor : ∀ x, ENNReal.ofReal ε • ν ≤ L x)
    (rows : ∀ x, totalVariation (K x) (L x) ≤ δ)
    (hP : K ∘ₘ P = P) (hQ : L ∘ₘ Q = Q) : totalVariation P Q ≤ δ/ε := by
  have ht := totalVariation_triangle (K ∘ₘ P) (L ∘ₘ P) (L ∘ₘ Q)
  have hr := row_error K L P rows
  have hc := minorized_contraction L ν hε.le hε1 minor P Q
  rw [hP] at hr
  rw [hQ] at hc
  rw [hP,hQ] at ht
  apply (le_div_iff₀ hε).mpr
  nlinarith

/-- Uniform full-mark rows and invariant propagation yield the joint
unconditioned mark error, before discarding any free/forced flag. -/
theorem mark_error (K L : Kernel X X) [IsMarkovKernel K] [IsMarkovKernel L]
    (M R : Kernel X Y) [IsMarkovKernel M] [IsMarkovKernel R]
    (P Q ν : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure ν] {ε δP δK : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (minor : ∀ x, ENNReal.ofReal ε • ν ≤ L x)
    (transitions : ∀ x, totalVariation (K x) (L x) ≤ δP)
    (marks : ∀ x, totalVariation (M x) (R x) ≤ δK)
    (hP : K ∘ₘ P = P) (hQ : L ∘ₘ Q = Q) :
    totalVariation (M ∘ₘ P) (R ∘ₘ Q) ≤ min 1 (δP/ε+δK) := by
  apply le_min (tv_le_one _ _)
  have ht := totalVariation_triangle (M ∘ₘ P) (R ∘ₘ P) (R ∘ₘ Q)
  have hr := row_error M R P marks
  have hc := channel_tv P Q R
  have hi := invariant_error K L P Q ν hε hε1 minor transitions hP hQ
  linarith

/-- Ratio normalization pays for both the numerator and the denominator.
The numerator is a subevent of the complete free event. -/
theorem conditioned_event (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (free event : Set Y) (hf : MeasurableSet free) (he : MeasurableSet event)
    {Δ : ℝ} (error : totalVariation P Q ≤ Δ) (positive : Δ < Q.real free) :
    0 < P.real free ∧
      |P.real (free ∩ event)/P.real free-Q.real (free ∩ event)/Q.real free| ≤
        2*Δ/(Q.real free-Δ) := by
  have hd := ((totalVariation_attained P Q).2 free hf).trans error
  have hn := ((totalVariation_attained P Q).2 (free ∩ event) (hf.inter he)).trans error
  have hΔ : 0 ≤ Δ := (totalVariation_nonnegative P Q).trans error
  have hq : 0 < Q.real free := hΔ.trans_lt positive
  have hp : 0 < P.real free := by linarith [(abs_le.mp hd).1]
  have hqr : 0 ≤ Q.real (free ∩ event)/Q.real free := div_nonneg measureReal_nonneg hq.le
  have hq1 : Q.real (free ∩ event)/Q.real free ≤ 1 :=
    (div_le_one hq).mpr (measureReal_mono inter_subset_left)
  have identity : P.real (free ∩ event)/P.real free-Q.real (free ∩ event)/Q.real free =
      ((P.real (free ∩ event)-Q.real (free ∩ event))+
        (Q.real (free ∩ event)/Q.real free)*(Q.real free-P.real free))/P.real free := by
    field_simp
    ring
  refine ⟨hp,?_⟩
  rw [identity,abs_div,abs_of_pos hp]
  calc
    _ ≤ (Δ+Δ)/P.real free := by
      apply div_le_div_of_nonneg_right _ hp.le
      apply (abs_add_le _ _).trans
      apply add_le_add hn
      rw [abs_mul,abs_of_nonneg hqr,abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left hd hqr).trans
        (by nlinarith : (Q.real (free ∩ event)/Q.real free)*Δ ≤ Δ)
    _ ≤ 2*Δ/(Q.real free-Δ) := by
      rw [show Δ+Δ=2*Δ by ring]
      exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr positive)
        (by linarith [(abs_le.mp hd).1])

theorem conditional_real (P : Measure Y) (free event : Set Y)
    (hf : MeasurableSet free) :
    (cond P free).real event=P.real (free ∩ event)/P.real free := by
  simp only [measureReal_def,cond_apply hf,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  ring

theorem conditioned_tv (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (free : Set Y) (hf : MeasurableSet free) {Δ : ℝ}
    (error : totalVariation P Q ≤ Δ) (positive : Δ < Q.real free) :
    0 < P.real free ∧ totalVariation (cond P free) (cond Q free) ≤
      min 1 (2*Δ/(Q.real free-Δ)) := by
  have hp := (conditioned_event P Q free ∅ hf MeasurableSet.empty error positive).1
  have hq := (totalVariation_nonnegative P Q).trans error |>.trans_lt positive
  have hnP : P free ≠ 0 := by
    intro h
    simp [measureReal_def,h] at hp
  have hnQ : Q free ≠ 0 := by
    intro h
    simp [measureReal_def,h] at hq
  have := cond_isProbabilityMeasure hnP
  have := cond_isProbabilityMeasure hnQ
  refine ⟨hp,le_min (tv_le_one _ _) ?_⟩
  let s := densityDecision (cond P free) (cond Q free)
  have hs := densityDecision_measurable (cond P free) (cond Q free)
  rw [(totalVariation_attained (cond P free) (cond Q free)).1]
  have hb := (conditioned_event P Q free s hf hs error positive).2
  rw [← conditional_real P free s hf,← conditional_real Q free s hf] at hb
  exact (le_abs_self _).trans (by simpa only [abs_sub_comm] using hb)

theorem all_free (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Δ : ℝ} (error : totalVariation P Q ≤ Δ) :
    totalVariation (cond P univ) (cond Q univ) ≤ Δ := by
  simpa [ProbabilityTheory.cond] using error

/-- A fixed deviation changes two payoff expectations, each charged by
the declared payoff range. A violation exceeding this bill survives. -/
theorem incentive_error (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (u v : Y → ℝ) (hu : Measurable u) (hv : Measurable v) {l r δ : ℝ}
    (hr : 0 ≤ r) (bu : ∀ x, l ≤ u x ∧ u x ≤ l + r)
    (bv : ∀ x, l ≤ v x ∧ v x ≤ l + r) (error : totalVariation P Q ≤ δ) :
    |((∫ x, u x ∂P)-(∫ x, v x ∂P))-
      ((∫ x, u x ∂Q)-(∫ x, v x ∂Q))| ≤ 2*r*δ := by
  have h1 := (oscillation P Q u hu hr bu).trans (mul_le_mul_of_nonneg_left error hr)
  have h2 := (oscillation P Q v hv hr bv).trans (mul_le_mul_of_nonneg_left error hr)
  rw [show ((∫ x, u x ∂P)-(∫ x, v x ∂P))-
      ((∫ x, u x ∂Q)-(∫ x, v x ∂Q))=
      ((∫ x, u x ∂P)-(∫ x, u x ∂Q))-
        ((∫ x, v x ∂P)-(∫ x, v x ∂Q)) by ring]
  exact (abs_sub _ _).trans (by linarith)

end
end MindFormal.A640Standards.KernelError
