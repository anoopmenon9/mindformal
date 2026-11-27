import MindFormal.Tools.A695GamesRoles.ZeroStart
import MindFormal.Tools.BrownianFiltration

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  (P : A630EncounterLaws.ScalarReference) (j₀ : J)

/-- Retained comparison innovations use increments of one of the ORIGINAL
finite Brownian sources, rather than an added independent Gaussian bank. -/
def retainedNoise (j : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt 2*P.blank)*(B j₀ (j+1) ω-B j₀ j ω)

def retainedContrast (target initial : ℝ) : ℕ → Ω → ℝ
  | 0, _ => initial
  | j+1, ω => P.rhoMinus (C := Fin 2)*retainedContrast target initial j ω+
      (1-P.rhoMinus (C := Fin 2))*target+retainedNoise (B := B) P j₀ j ω

include hB in
omit [IsProbabilityMeasure μ] in
theorem retainedNoise_law (j : ℕ) :
    HasLaw (retainedNoise (B := B) P j₀ j) (gaussianReal 0 (contrastNoise P)) μ := by
  have hi := (hB.brownian j₀).hasLaw_sub ((j:ℝ≥0)+1) (j : ℝ≥0)
  have hd : nndist (((j:ℝ≥0)+1).1) ((j:ℝ≥0).1) = (1:ℝ≥0) := by
    apply NNReal.eq
    simp only [coe_nndist,Real.dist_eq]
    norm_num [NNReal.val_eq_coe]
  rw [hd] at hi
  have h := gaussianReal_const_mul hi (Real.sqrt 2*P.blank)
  have hv : NNReal.mk ((Real.sqrt 2*P.blank)^2) (sq_nonneg _)*1 = contrastNoise P := by
    apply NNReal.eq
    change (Real.sqrt 2*P.blank)^2*1=2*P.blank^2
    norm_num [mul_pow,Real.sq_sqrt]
  rw [hv,mul_zero] at h
  exact h

include hB in
omit [IsProbabilityMeasure μ] in
theorem retainedContrast_measurable (target initial : ℝ) (j : ℕ) :
    Measurable[ℱ (j:ℝ≥0)] (retainedContrast (B := B) P j₀ target initial j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have hj : (j:ℝ≥0) ≤ (j:ℝ≥0)+1 := le_add_of_nonneg_right zero_le
    have hp := ih.mono (ℱ.mono hj) le_rfl
    have hc : ((j+1:ℕ):ℝ≥0) = (j:ℝ≥0)+1 := by
      apply NNReal.eq
      norm_num
    change Measurable[ℱ ((j+1:ℕ):ℝ≥0)] (fun ω ↦
      P.rhoMinus (C := Fin 2)*retainedContrast (B := B) P j₀ target initial j ω+
        (1-P.rhoMinus (C := Fin 2))*target+retainedNoise (B := B) P j₀ j ω)
    rw [hc]
    exact ((hp.const_mul (P.rhoMinus (C := Fin 2))).add_const ((1-P.rhoMinus (C := Fin 2))*target)).add
      (((hB.measurable_le j₀ le_rfl).sub (hB.measurable_le j₀ hj)).const_mul (Real.sqrt 2*P.blank))

/-- Construction of the named averaged III comparison with deterministic
start on the supplied ground. This construction is a retained-value
comparison, and supplies no full nonlinear native experiment. -/
def brownianComparison (payoffGap initial : ℝ) : ZeroStartComparison μ P payoffGap initial where
  contrast := retainedContrast (B := B) P j₀ (P.gain*payoffGap) initial
  innovation := retainedNoise (B := B) P j₀
  preparation := by
    rw [gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  innovation_law := retainedNoise_law hB P j₀
  independent j := by
    have hj : (j:ℝ≥0) ≤ j+1 := le_add_of_nonneg_right zero_le
    have hi := hB.indepFun_increment j₀ hj
      (retainedContrast_measurable hB P j₀ (P.gain*payoffGap) initial j)
    exact hi.comp measurable_id (measurable_const.mul measurable_id)
  averagedIII _ := Filter.Eventually.of_forall fun _ ↦ rfl

end
end MindFormal.A695GamesRoles
