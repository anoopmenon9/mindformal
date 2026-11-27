import MindFormal.Tools.A695GamesRoles.ScalarCorner
import MindFormal.Tools.A695GamesRoles.Returns
import MindFormal.Tools.A617Transaction.HeldGaussian

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

def transientVariance (rho : ℝ) (w : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | j+1 => ⟨rho^2, sq_nonneg rho⟩*transientVariance rho w j+w

theorem transientVariance_formula {rho : ℝ} (h0 : 0 < rho) (h1 : rho < 1)
    (w : ℝ≥0) (j : ℕ) :
    (transientVariance rho w j : ℝ) = w*(1-rho^(2*j))/(1-rho^2) := by
  have hd : 1-rho^2 ≠ 0 := ne_of_gt (by nlinarith)
  induction j with
  | zero => simp [transientVariance]
  | succ j ih =>
    change rho^2*(transientVariance rho w j : ℝ)+w = _
    rw [ih]
    have hp : rho^(2*(j+1)) = rho^(2*j)*rho^2 := by rw [Nat.mul_add, pow_add]
    rw [hp]
    field_simp
    ring

/-- The deterministic entering contrast, rather than a stationary entering
variance. The averaged III step is precisely the source's named scalar
acquisition corner, with its rate and payoff-to-value factor computed in P. -/
structure ZeroStartComparison {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : A630EncounterLaws.ScalarReference) (payoffGap initial : ℝ) where
  contrast : ℕ → Ω → ℝ
  innovation : ℕ → Ω → ℝ
  preparation : HasLaw (contrast 0) (gaussianReal initial 0) μ
  innovation_law : ∀ j, HasLaw (innovation j) (gaussianReal 0 (contrastNoise P)) μ
  independent : ∀ j, IndepFun (contrast j) (innovation j) μ
  averagedIII : ∀ j, contrast (j+1) =ᵐ[μ] fun ω ↦
    P.rhoMinus (C := Fin 2)*contrast j ω+
      (1-P.rhoMinus (C := Fin 2))*(P.gain*payoffGap)+innovation j ω

namespace ZeroStartComparison
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : A630EncounterLaws.ScalarReference} {payoffGap initial : ℝ}
  (D : ZeroStartComparison μ P payoffGap initial)

def mean (_D : ZeroStartComparison μ P payoffGap initial) (j : ℕ) : ℝ :=
  acquiredMean (P.rhoMinus (C := Fin 2)) (P.gain*payoffGap) initial j
def variance (_D : ZeroStartComparison μ P payoffGap initial) (j : ℕ) : ℝ≥0 :=
  transientVariance (P.rhoMinus (C := Fin 2)) (contrastNoise P) j
def probability (j : ℕ) : ℝ := μ.real {ω | 0 < D.contrast j ω}

omit [IsProbabilityMeasure μ] in
theorem law (j : ℕ) : HasLaw (D.contrast j) (gaussianReal (D.mean j) (D.variance j)) μ := by
  induction j with
  | zero => simpa only [mean, acquiredMean_zero, variance, transientVariance] using D.preparation
  | succ j ih =>
    let rho := P.rhoMinus (C := Fin 2)
    have hc := gaussianReal_add_const (gaussianReal_const_mul ih rho) ((1-rho)*(P.gain*payoffGap))
    have hn := gaussianReal_add_gaussianReal_of_indepFun
      ((D.independent j).comp (φ := fun x ↦ rho*x+(1-rho)*(P.gain*payoffGap))
        (ψ := id) (by fun_prop) measurable_id) hc (D.innovation_law j)
    have hl : HasLaw (fun ω ↦ rho*D.contrast j ω+(1-rho)*(P.gain*payoffGap)+D.innovation j ω)
        (gaussianReal (rho*D.mean j+(1-rho)*(P.gain*payoffGap))
          (NNReal.mk (rho^2) (sq_nonneg rho)*D.variance j+contrastNoise P)) μ := by
      refine ⟨((ih.aemeasurable.const_mul rho).add_const _).add (D.innovation_law j).aemeasurable, ?_⟩
      simpa only [Function.comp_def, id_eq, Pi.add_def, add_zero] using hn
    have hm : rho*D.mean j+(1-rho)*(P.gain*payoffGap) = D.mean (j+1) :=
      (acquiredMean_step rho (P.gain*payoffGap) initial j).symm
    rw [hm] at hl
    exact hl.congr (D.averagedIII j)

omit [IsProbabilityMeasure μ] in
theorem variance_formula (j : ℕ) : (D.variance j : ℝ) =
    (contrastNoise P : ℝ)*(1-P.rhoMinus (C := Fin 2)^(2*j))/(1-P.rhoMinus (C := Fin 2)^2) :=
  transientVariance_formula P.retentions.2.1 P.retentions.2.2 _ j

omit [IsProbabilityMeasure μ] in
theorem probability_eq (j : ℕ) : D.probability j =
    if D.variance j = 0 then (if 0 < D.mean j then 1 else 0)
    else A617Market.normalCDF (D.mean j/Real.sqrt (D.variance j)) := by
  by_cases hz : D.variance j = 0
  · rw [ite_eq_left hz]
    exact A617Transaction.HeldGaussian.gaussian_zero_positive_chance (by simpa only [hz] using D.law j)
  · rw [ite_eq_right hz]
    exact A617Market.gaussian_positive_chance (D.law j) hz

omit [IsProbabilityMeasure μ] in
theorem first_reply (negative : initial < 0) : D.probability 0 = 0 := by
  rw [D.probability_eq]
  simp only [variance, transientVariance, mean, acquiredMean_zero, ite_true,
    ite_eq_right (not_lt_of_ge negative.le)]

end ZeroStartComparison

def fourMeansH : Fin 4 → ℝ := ![-1,1/2,5/4,13/8]
def fourMeansS : Fin 4 → ℝ := fun _ ↦ -1
def fourRepliesH : Fin 4 → Bool := ![false,true,true,true]
def fourRepliesS : Fin 4 → Bool := fun _ ↦ false
def fourPayoffsH : Fin 4 → ℝ := ![-2,4,4,4]
def fourPayoffsS : Fin 4 → ℝ := fun _ ↦ 1

/-- The four free reads occur BEFORE their respective exposure blocks.
Every training block has the same equal-action net delivery in both arms. -/
theorem four_encounter_arithmetic :
    (∀ j : Fin 4, acquiredMean (1/2) 2 (-1) j.val = fourMeansH j) ∧
    (∀ j : Fin 4, acquiredMean (1/2) (-1) (-1) j.val = fourMeansS j) ∧
    payoffGap 4 2 1 (1/10) = -12/5 ∧ payoffGap 4 2 1 (3/4) = 3/2 ∧
    (∑ j, fourPayoffsH j) = 10 ∧ (∑ j, fourPayoffsS j) = 4 ∧
    ((3/4:ℝ)^2-(1/10)^2) = 221/400 ∧
    ((∑ j : Fin 4, ((3/4:ℝ)-(if fourRepliesH j then 1 else 0))^2)/4) = 3/16 ∧
    ((3/16:ℝ)-(1/100)) = 71/400 ∧
    ((4-2:ℝ)/2) = 1 ∧ (0-3:ℝ)+9 = 6 ∧ (-8-4:ℝ) = -12 := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [acquiredMean, fourMeansH]
  · intro j; fin_cases j <;> norm_num [acquiredMean, fourMeansS]
  · norm_num [payoffGap, fourPayoffsH, fourPayoffsS, fourRepliesH,
      Fin.sum_univ_succ]

end
end MindFormal.A695GamesRoles
