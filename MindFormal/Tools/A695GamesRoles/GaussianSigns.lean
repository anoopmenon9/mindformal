import MindFormal.Tools.A695GamesRoles.ZeroStart
import Mathlib.Probability.Moments.Variance

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem gaussian_deviation_le {X : Ω → ℝ} {mean : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal mean v) μ) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c ≤ |X ω-mean|} ≤ (v:ℝ)/c^2 := by
  have hm := hX.integral_eq
  rw [integral_id_gaussianReal] at hm
  have hv := hX.variance_eq
  rw [variance_id_gaussianReal] at hv
  have hd := meas_ge_le_variance_div_sq (hX.memLp (memLp_id_gaussianReal 2)) hc
  rw [hm,hv] at hd
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  simpa only [← measureReal_def,ENNReal.toReal_ofReal
    (div_nonneg (NNReal.coe_nonneg v) (sq_nonneg c))] using h

theorem gaussian_positive_lower {X : Ω → ℝ} {mean : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal mean v) μ) (hm : 0 < mean) :
    1-(v:ℝ)/mean^2 ≤ μ.real {ω | 0 < X ω} := by
  have hn := hX.aemeasurable.nullMeasurableSet_preimage (measurableSet_Ioi (a := (0:ℝ)))
  have hp := probReal_compl_eq_one_sub₀ (μ := μ) hn
  have hs : {ω | ¬(0 < X ω)} ⊆ {ω | mean ≤ |X ω-mean|} := by
    intro ω hω
    change ¬(0 < X ω) at hω
    change mean ≤ |X ω-mean|
    have hx := le_of_not_gt hω
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hb := (measureReal_mono hs).trans (gaussian_deviation_le hX hm)
  change μ.real {ω | ¬(0 < X ω)} = 1-μ.real {ω | 0 < X ω} at hp
  linarith

theorem gaussian_positive_upper {X : Ω → ℝ} {mean : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal mean v) μ) (hm : mean < 0) :
    μ.real {ω | 0 < X ω} ≤ (v:ℝ)/mean^2 := by
  have hs : {ω | 0 < X ω} ⊆ {ω | -mean ≤ |X ω-mean|} := by
    intro ω hω
    change 0 < X ω at hω
    change -mean ≤ |X ω-mean|
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hb := (measureReal_mono hs).trans (gaussian_deviation_le hX (neg_pos.mpr hm))
  simpa only [neg_sq] using hb

theorem transientVariance_le (w : ℝ≥0) (j : ℕ) :
    (transientVariance (1/2) w j : ℝ) ≤ (4/3)*(w:ℝ) := by
  rw [transientVariance_formula (by norm_num) (by norm_num)]
  have hp : 0 ≤ (1/2:ℝ)^(2*j) := pow_nonneg (by norm_num) _
  have hw := NNReal.coe_nonneg w
  norm_num only [one_div,inv_pow,one_pow] at *
  nlinarith [mul_nonneg hw hp]

/-- Quantitative positive-noise form of the three MY1.7 tests. The first
read precedes all learning and therefore remains the deterministic negative
start. Bounds are sufficient, not an assumed accuracy or return verdict. -/
theorem four_gaussian_tests {P : A630EncounterLaws.ScalarReference}
    (D_H : ZeroStartComparison μ P 2 (-1)) (D_S : ZeroStartComparison μ P (-1) (-1))
    (gain : P.gain=1) (rho : P.rhoMinus (C := Fin 2)=1/2)
    (small : (contrastNoise P : ℝ) < 1/10000) :
    let pH := (∑ j : Fin 4, D_H.probability j)/4
    let pS := (∑ j : Fin 4, D_S.probability j)/4
    1/2 < pH ∧ 9/16-(1/2)*pH > 1/100+(4/5)*pS ∧
      0 < 221/400-(13/10)*D_H.probability 0 := by
  have hmH (j : Fin 4) : D_H.mean j = fourMeansH j := by
    simpa only [ZeroStartComparison.mean,gain,one_mul,rho] using four_encounter_arithmetic.1 j
  have hmS (j : Fin 4) : D_S.mean j = -1 := by
    simpa only [ZeroStartComparison.mean,gain,one_mul,rho,fourMeansS] using
      four_encounter_arithmetic.2.1 j
  have hvH (j : Fin 4) : (D_H.variance j : ℝ) ≤ (4/3)*(contrastNoise P:ℝ) := by
    simpa only [ZeroStartComparison.variance,rho] using transientVariance_le (contrastNoise P) j
  have hvS (j : Fin 4) : (D_S.variance j : ℝ) ≤ (4/3)*(contrastNoise P:ℝ) := by
    simpa only [ZeroStartComparison.variance,rho] using transientVariance_le (contrastNoise P) j
  have hH (j : Fin 4) (hj : j ≠ 0) : 99/100 < D_H.probability j := by
    have hmean : 1/2 ≤ D_H.mean j := by
      rw [hmH]
      fin_cases j <;> first | exact (hj rfl).elim | norm_num [fourMeansH]
    have hl := gaussian_positive_lower (D_H.law j) (by linarith : 0 < D_H.mean j)
    have he : (D_H.variance j:ℝ)/(D_H.mean j)^2 < 1/100 := by
      apply (div_lt_iff₀ (sq_pos_of_pos (by linarith : 0 < D_H.mean j))).mpr
      nlinarith [hvH j,sq_nonneg (D_H.mean j-1/2)]
    exact lt_of_lt_of_le (by linarith) hl
  have hS (j : Fin 4) : D_S.probability j < 1/100 := by
    have hl := gaussian_positive_upper (D_S.law j) (by rw [hmS]; norm_num)
    rw [hmS] at hl
    norm_num at hl
    exact lt_of_le_of_lt hl (by linarith [hvS j])
  have h0 := D_H.first_reply (by norm_num)
  have hu (j : Fin 4) : D_H.probability j ≤ 1 := measureReal_le_one
  dsimp only
  simp only [Fin.sum_univ_succ] at *
  have h1 := hH 1 (by decide)
  have h2 := hH 2 (by decide)
  have h3 := hH 3 (by decide)
  have s0 := hS 0
  have s1 := hS 1
  have s2 := hS 2
  have s3 := hS 3
  have u1 := hu 1
  have u2 := hu 2
  have u3 := hu 3
  norm_num at h1 h2 h3 s0 s1 s2 s3 u1 u2 u3 ⊢
  refine ⟨?_,?_,?_⟩ <;> linarith

end
end MindFormal.A695GamesRoles
