import MindFormal.Example.ValueWitnesses.ResponseBanks
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false

namespace MindFormal.NativeBrownianValues
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Real
open ValueWitnesses.ResponseBanks

variable {Ω : Type*} [MeasurableSpace Ω]

def endpoint (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (i : Fin 2) (b : Fin 2) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((experiment false G hG t).supportHistory ω).v t i b ()

theorem endpoint_eq (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (i : Fin 2) (b : Fin 2) (t : ℝ≥0) :
    endpoint G hG i b t =ᵐ[G.μ] G.brownian (.inr (.inr (.inl (i,b,())))) t := by
  filter_upwards [zero_response_native_value G hG t] with ω hω
  simpa only [endpoint, Real.toNNReal_coe] using hω t ⟨t.coe_nonneg, le_rfl⟩ i b

theorem law (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (i : Fin 2) (b : Fin 2) (t : ℝ≥0) :
    HasLaw (endpoint G hG i b t) (gaussianReal 0 t) G.μ := by
  exact ((G.isBrownian (.inr (.inr (.inl (i,b,()))))).hasLaw_eval t).congr
    (endpoint_eq G hG i b t)

theorem variance (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (i : Fin 2) (b : Fin 2) (t : ℝ≥0) :
    Var[endpoint G hG i b t; G.μ] = t := by
  rw [(law G hG i b t).variance_eq, variance_id_gaussianReal]

theorem gaussian_interval_bound {v : ℝ≥0} (positive : 0 < v) {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal 0 v).real (Icc (-R) R) ≤ 2 * R / √(2 * π * v) := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ (ne_of_gt positive)]
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
  calc
    (∫ x in Icc (-R) R, gaussianPDFReal 0 v x) ≤
        ∫ _ in Icc (-R) R, (√(2 * π * v))⁻¹ := by
      apply setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
        (integrableOn_const (s := Icc (-R) R) (hs := by simp [Real.volume_Icc]))
        measurableSet_Icc
      intro x _
      unfold gaussianPDFReal
      apply mul_le_of_le_one_right (by positivity)
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (sq_nonneg _)) (by positivity))
    _ = 2 * R / √(2 * π * v) := by
      simp only [integral_const, measureReal_restrict_apply_univ,
        Real.volume_real_Icc_of_le (by linarith : -R ≤ R), smul_eq_mul]
      ring

theorem concentration_vanishes (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (i : Fin 2) (b : Fin 2) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ ↦ G.μ.real {ω | |endpoint G hG i b (n + 1) ω| ≤ R})
      atTop (𝓝 0) := by
  have hbound (n : ℕ) :
      G.μ.real {ω | |endpoint G hG i b (n + 1) ω| ≤ R} ≤
        2 * R / √(2 * π * (n + 1 : ℝ)) := by
    have hl := (law G hG i b (n + 1)).map_eq
    have hm := (law G hG i b (n + 1)).aemeasurable
    have he : {ω | |endpoint G hG i b (n + 1) ω| ≤ R} =
        (endpoint G hG i b (n + 1)) ⁻¹' Icc (-R) R := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_Icc, abs_le]
    rw [he, Measure.real, ← Measure.map_apply_of_aemeasurable hm measurableSet_Icc, hl]
    exact gaussian_interval_bound (by positivity) hR
  have hlarge : Tendsto (fun n : ℕ ↦ (2 * π * (n + 1 : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hz : Tendsto (fun n : ℕ ↦ 2 * R / √(2 * π * (n + 1 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlarge)
  exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hbound hz

theorem gaussian_char_norm_limit {t : ℝ} (nonzero : t ≠ 0) :
    Tendsto (fun n : ℕ ↦ ‖charFun (gaussianReal 0 (n + 1)) t‖) atTop (𝓝 0) := by
  have he (n : ℕ) : ‖charFun (gaussianReal 0 (n + 1)) t‖ =
      Real.exp (-t ^ 2 / 2) ^ (n + 1) := by
    rw [charFun_gaussianReal, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    norm_num [pow_two, Complex.mul_re, Complex.mul_im]
    ring
  simp_rw [he]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero nonzero]))).comp
      (tendsto_add_atTop_nat 1)

theorem unbounded_values (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (i : Fin 2) (b : Fin 2) :
    ∀ᵐ ω ∂G.μ, ∀ R : ℝ, ∃ n : ℕ, R < |endpoint G hG i b (n + 1) ω| := by
  let := G.probability
  have hn (R : ℕ) : ∀ᵐ ω ∂G.μ, ¬ ∀ n : ℕ, |endpoint G hG i b (n + 1) ω| ≤ R := by
    apply ae_iff.mpr
    simp only [not_not]
    change G.μ {ω | ∀ n : ℕ, |endpoint G hG i b (n + 1) ω| ≤ R} = 0
    have hmono (n : ℕ) :
        G.μ.real {ω | ∀ k : ℕ, |endpoint G hG i b (k + 1) ω| ≤ R} ≤
          G.μ.real {ω | |endpoint G hG i b (n + 1) ω| ≤ R} :=
      measureReal_mono (μ := G.μ) (s₁ := {ω | ∀ k : ℕ,
        |endpoint G hG i b (k + 1) ω| ≤ R})
        (s₂ := {ω | |endpoint G hG i b (n + 1) ω| ≤ R}) (fun _ hω ↦ hω n)
    have hle : G.μ.real {ω | ∀ n : ℕ, |endpoint G hG i b (n + 1) ω| ≤ R} ≤ 0 :=
      ge_of_tendsto (concentration_vanishes G hG i b (R := (R : ℝ))
        (Nat.cast_nonneg R)) (.of_forall hmono)
    have hz : (G.μ {ω | ∀ n : ℕ, |endpoint G hG i b (n + 1) ω| ≤ R}).toReal = 0 :=
      le_antisymm hle ENNReal.toReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
  filter_upwards [ae_all_iff.mpr hn] with ω hω R
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have hnot := hω k
  push Not at hnot
  obtain ⟨n,hn⟩ := hnot
  exact ⟨n,hk.trans hn⟩

theorem no_distribution_limit (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (i : Fin 2) (b : Fin 2) (L : Ω → ℝ) :
    let _ : IsProbabilityMeasure G.μ := G.probability
    ¬ TendstoInDistribution (fun n : ℕ ↦ endpoint G hG i b (n + 1)) atTop L
      (fun _ ↦ G.μ) G.μ := by
  dsimp only
  let := G.probability
  intro h
  let ν := G.μ.map L
  have hprob : IsProbabilityMeasure ν := inferInstance
  let := hprob
  have hzero : charFun ν (0 : ℝ) ≠ 0 := by simp
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), charFun ν t ≠ 0 :=
    continuous_charFun.continuousAt.eventually_ne hzero
  obtain ⟨t, ht, hpos⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)).exists
  have hl := (h.tendsto_charFun t).norm
  simp_rw [(law G hG i b _).map_eq] at hl
  have hn : ‖charFun ν t‖ = 0 := tendsto_nhds_unique hl
    (gaussian_char_norm_limit (ne_of_gt hpos))
  exact ht (norm_eq_zero.mp hn)

theorem no_probability_limit (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (i : Fin 2) (b : Fin 2) (L : Ω → ℝ) :
    ¬ TendstoInMeasure G.μ (fun n : ℕ ↦ endpoint G hG i b (n + 1)) atTop L := by
  let := G.probability
  intro h
  exact no_distribution_limit G hG i b L
    (h.tendstoInDistribution fun n ↦ (law G hG i b (n + 1)).aemeasurable)

theorem no_ae_limit (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (i : Fin 2) (b : Fin 2) (L : Ω → ℝ) (measurable_L : AEMeasurable L G.μ) :
    ¬ (∀ᵐ ω ∂G.μ, Tendsto (fun n : ℕ ↦ endpoint G hG i b (n + 1) ω) atTop (𝓝 (L ω))) := by
  let := G.probability
  intro h
  exact no_distribution_limit G hG i b L
    (tendstoInDistribution_of_ae_tendsto
      (fun n ↦ (law G hG i b (n + 1)).aemeasurable) measurable_L h)

theorem variance_unbounded (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (i : Fin 2) (b : Fin 2) :
    Tendsto (fun n : ℕ ↦ Var[endpoint G hG i b (n + 1); G.μ]) atTop atTop := by
  simp_rw [variance]
  simpa only [Function.comp_def, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
    Nat.cast_add, Nat.cast_one] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

end
end MindFormal.NativeBrownianValues
