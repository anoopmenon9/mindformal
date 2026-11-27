import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ConditionalProbability
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
attribute [local instance] Classical.propDecidable

/-- 02.19 F9, 03.15 S3, 03.18 FR11: second moments charge an exceptional
set by M sqrt(p). The probability measure, nonnegative read, MemLp 2,
nonnegative M, second-moment bound and exceptional mass bound are explicit.
This is Cauchy--Schwarz, independent of any finite-horizon corridor. -/
theorem live_second_moment_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : Set Ω) (X : Ω → ℝ)
    (hn : ∀ z, 0 ≤ X z) (hX : MemLp X 2 μ) {M p : ℝ}
    (hM : 0 ≤ M) (hsecond : (∫ z, X z ^ 2 ∂μ) ≤ M^2)
    (hbad : μ.real bad ≤ p) :
    (∫ z in bad, X z ∂μ) ≤ M*Real.sqrt p := by
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ.restrict bad) Real.HolderConjugate.two_two
    (f := X) (g := fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall (fun _ ↦ zero_le_one))
    (by simpa using hX.restrict bad) (by simpa using (memLp_const (1 : ℝ) :
      MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 (μ.restrict bad)))
  simp only [mul_one,Real.rpow_two,one_pow,integral_const,smul_eq_mul,mul_one,
    Measure.real,Measure.restrict_apply_univ] at hcs
  change (∫ z in bad, X z ∂μ) ≤
    (∫ z in bad, X z^2 ∂μ)^(1/(2:ℝ)) * (μ.real bad)^(1/(2:ℝ)) at hcs
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hcs
  have hs : (∫ z in bad, X z^2 ∂μ) ≤ M^2 :=
    (setIntegral_le_integral hX.integrable_sq
      (Filter.Eventually.of_forall (fun z ↦ sq_nonneg (X z)))).trans hsecond
  have hroot : Real.sqrt (∫ z in bad, X z^2 ∂μ) ≤ M := by
    calc
      _ ≤ Real.sqrt (M^2) := Real.sqrt_le_sqrt hs
      _ = M := Real.sqrt_sq hM
  exact hcs.trans (mul_le_mul hroot (Real.sqrt_le_sqrt hbad)
    (Real.sqrt_nonneg _) hM)

/-- 02.19 F9: for a nonnegative uncensored L2 latency, a measurable good
set of failure at most p and a window [L,U] there imply the displayed lower
and upper means. L,U,M are nonnegative and the global second moment is
bounded by M squared. No moment assumption is inferred from the corridor. -/
theorem live_window_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good : Set Ω)
    (hg : MeasurableSet good) (X : Ω → ℝ) (hn : ∀ z, 0 ≤ X z)
    (hX : MemLp X 2 μ) {L U M p : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hM : 0 ≤ M) (hsecond : (∫ z, X z^2 ∂μ) ≤ M^2)
    (hbad : μ.real goodᶜ ≤ p) (hw : ∀ z ∈ good, X z ∈ Icc L U) :
    L*(1-p) ≤ ∫ z, X z ∂μ ∧ (∫ z, X z ∂μ) ≤ U+M*Real.sqrt p := by
  have hi : Integrable X μ := hX.integrable (by norm_num)
  have hsplit := integral_add_compl hg hi
  have hmass := probReal_add_probReal_compl (μ := μ) hg
  have hlo : μ.real good * L ≤ ∫ z in good, X z ∂μ := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) hi.integrableOn hg
      (fun z hz ↦ (hw z hz).1)
  have hup : (∫ z in good, X z ∂μ) ≤ μ.real good * U := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on hi.integrableOn (integrable_const _) hg
      (fun z hz ↦ (hw z hz).2)
  have hb0 : 0 ≤ ∫ z in goodᶜ, X z ∂μ := integral_nonneg hn
  have hb := live_second_moment_tail μ goodᶜ X hn hX hM hsecond hbad
  have hm1 : μ.real good ≤ 1 := by
    simp
  have hl := mul_le_mul_of_nonneg_left hbad hL
  have hu := mul_le_mul_of_nonneg_right hm1 hU
  constructor <;> nlinarith

/-- 03.15 S3, 03.18 FR11--FR12: an actual pair of nonnegative uncensored
reads separated by Delta on a measurable event of mass at least 1-p has
mean gap at least (1-p)Delta-M sqrt(p). The slow read is integrable, the
fast read is L2 with second moment <=M squared; Delta,M are nonnegative.
This proves the tail step explicitly and permits dependence of the reads. -/
theorem live_mean_gap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good : Set Ω)
    (hg : MeasurableSet good) (slow fast : Ω → ℝ)
    (hsn : ∀ z, 0 ≤ slow z) (hfn : ∀ z, 0 ≤ fast z)
    (hsi : Integrable slow μ) (hfi : MemLp fast 2 μ)
    {Δ M p : ℝ} (hΔ : 0 ≤ Δ) (hM : 0 ≤ M)
    (hsecond : (∫ z, fast z^2 ∂μ) ≤ M^2)
    (hbad : μ.real goodᶜ ≤ p) (hgap : ∀ z ∈ good, Δ ≤ slow z-fast z) :
    (1-p)*Δ-M*Real.sqrt p ≤ (∫ z, slow z ∂μ)-(∫ z, fast z ∂μ) := by
  have hif : Integrable fast μ := hfi.integrable (by norm_num)
  have hd := hsi.sub hif
  have hsplit := integral_add_compl hg hd
  have hlo : μ.real good * Δ ≤ ∫ z in good, (slow z-fast z) ∂μ := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) hd.integrableOn hg hgap
  have hoff : -(∫ z in goodᶜ, fast z ∂μ) ≤
      ∫ z in goodᶜ, (slow z-fast z) ∂μ := by
    rw [← integral_neg]
    exact integral_mono hif.integrableOn.neg hd.integrableOn
      (fun z ↦ by linarith [hsn z])
  have ht := live_second_moment_tail μ goodᶜ fast hfn hfi hM hsecond hbad
  have hm := probReal_add_probReal_compl (μ := μ) hg
  have hc := mul_le_mul_of_nonneg_right hbad hΔ
  simp only [Pi.sub_apply] at hsplit
  rw [integral_sub hsi hif] at hsplit
  nlinarith

/-- 02.15 opportunities, 02.19 correct trials, 03.18 confidence groups:
conditioning means restriction and normalization of the actual probability
measure. For a measurable group A the real probability is its intersection
mass divided by its own group mass; no conditional failure is borrowed from
an unconditional one. This identity includes zero-mass groups algebraically. -/
theorem live_cond_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A B : Set Ω)
    (hA : MeasurableSet A) :
    (cond μ A).real B = μ.real (A ∩ B)/μ.real A := by
  rw [Measure.real,cond_apply hA,ENNReal.toReal_mul,ENNReal.toReal_inv]
  change (μ.real A)⁻¹ * μ.real (A ∩ B) = _
  ring

/-- 02.19 F9: if every good path is a correct trial, conditioning on the
positive measurable correct-trial group preserves the original failure
allowance p. The proof uses normalization by a probability <=1; it does not
replace this sharper estimate by p/(1-p). -/
theorem live_cond_failure_of_good_subset {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A good : Set Ω)
    (hA : MeasurableSet A) (hg : MeasurableSet good) (hpos : 0 < μ.real A)
    (hsub : good ⊆ A) {p : ℝ} (hbad : μ.real goodᶜ ≤ p) :
    (cond μ A).real goodᶜ ≤ p := by
  have hne : μ A ≠ 0 := by
    intro h; have : μ.real A = 0 := by simp [Measure.real,h]
    linarith
  let := cond_isProbabilityMeasure (μ := μ) hne
  have htot := probReal_add_probReal_compl (μ := μ) hg
  have hctot := probReal_add_probReal_compl (μ := cond μ A) hg
  have hle : μ.real A ≤ 1 := by
    simp
  have hcg : μ.real good ≤ (cond μ A).real good := by
    rw [live_cond_real μ A good hA,inter_eq_right.mpr hsub]
    exact (le_div_iff₀ hpos).mpr (mul_le_of_le_one_right (measureReal_nonneg) hle)
  linarith

end
end MindFormal
