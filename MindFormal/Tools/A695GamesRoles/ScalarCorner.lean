import MindFormal.Tools.A695GamesRoles.Scalar

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def contrastVariance (P : A630EncounterLaws.ScalarReference) : ℝ≥0 :=
  ⟨A617Market.contrastVariance (P.rhoMinus (C := Fin 2)) P.blank,
    (A617Market.contrast_variance_positive P.retentions.2.1 P.retentions.2.2
      P.blank_positive).le⟩

def contrastNoise (P : A630EncounterLaws.ScalarReference) : ℝ≥0 :=
  ⟨2*P.blank^2, by positivity⟩

theorem contrast_balance (P : A630EncounterLaws.ScalarReference) :
    NNReal.mk (P.rhoMinus (C := Fin 2)^2) (sq_nonneg _)*contrastVariance P+
      contrastNoise P=contrastVariance P := by
  apply NNReal.eq
  exact A617Market.contrast_variance_balance P.retentions.2.1 P.retentions.2.2

/-- The printed constant-gain, quiet-focus, uniform-exposure scalar III
comparison, with fixed trace/delivery filters, omitted query writes and
fixed-dispersion preparation. The averaged equation is its acquisition
certificate, not a new strategy-update equation for the unrestricted mind.
Its target and contraction are computed from the primitive III parameters. -/
structure ScalarComparison (P : A630EncounterLaws.ScalarReference) (payoffGap initial : ℝ) where
  contrast : ℕ → Ω → ℝ
  innovation : ℕ → Ω → ℝ
  preparation : HasLaw (contrast 0) (gaussianReal initial (contrastVariance P)) μ
  innovation_law : ∀ j, HasLaw (innovation j) (gaussianReal 0 (contrastNoise P)) μ
  independent : ∀ j, IndepFun (contrast j) (innovation j) μ
  averagedIII : ∀ j, contrast (j+1) =ᵐ[μ] fun ω ↦
    P.rhoMinus (C := Fin 2)*contrast j ω+
      (1-P.rhoMinus (C := Fin 2))*(P.gain*payoffGap)+innovation j ω

namespace ScalarComparison
variable {P : A630EncounterLaws.ScalarReference} {payoffGap initial : ℝ}
  (D : ScalarComparison (μ := μ) P payoffGap initial)

def mean (_D : ScalarComparison (μ := μ) P payoffGap initial) (j : ℕ) : ℝ :=
  acquiredMean (P.rhoMinus (C := Fin 2)) (P.gain*payoffGap) initial j
def scale (_D : ScalarComparison (μ := μ) P payoffGap initial) : ℝ := Real.sqrt (contrastVariance P)
def probability (j : ℕ) : ℝ := μ.real {ω | 0 < D.contrast j ω}
def limitProbability : ℝ := A617Market.normalCDF ((P.gain*payoffGap)/D.scale)

omit [IsProbabilityMeasure μ] in
theorem scale_positive : 0 < D.scale := Real.sqrt_pos.mpr
  (A617Market.contrast_variance_positive P.retentions.2.1 P.retentions.2.2 P.blank_positive)

omit [IsProbabilityMeasure μ] in
theorem law (j : ℕ) :
    HasLaw (D.contrast j) (gaussianReal (D.mean j) (contrastVariance P)) μ :=
  scalar_gaussian_path D.contrast D.innovation _ _ _ _ _ D.preparation
    D.innovation_law D.independent D.averagedIII (contrast_balance P) j

omit [IsProbabilityMeasure μ] in
theorem probability_eq (j : ℕ) : D.probability j=A617Market.normalCDF (D.mean j/D.scale) := by
  exact A617Market.gaussian_positive_chance (D.law j)
    (ne_of_gt (by exact_mod_cast
      A617Market.contrast_variance_positive P.retentions.2.1 P.retentions.2.2 P.blank_positive))

omit [IsProbabilityMeasure μ] in
theorem rate (j : ℕ) :
    |D.probability j-D.limitProbability| ≤
      (Real.sqrt (2*Real.pi))⁻¹/D.scale * |initial-P.gain*payoffGap| *
        P.rhoMinus (C := Fin 2)^j := by
  rw [D.probability_eq]
  have h := scalar_response_rate (ρ := P.rhoMinus (C := Fin 2))
    (target := P.gain*payoffGap) (initial := initial) D.scale_positive j
  simpa only [mean,limitProbability,abs_of_pos P.retentions.2.1] using h

omit [IsProbabilityMeasure μ] in
theorem convergence : Tendsto D.probability atTop (𝓝 D.limitProbability) := by
  have h := scalar_response_limit (ρ := P.rhoMinus (C := Fin 2))
    (target := P.gain*payoffGap) (initial := initial)
    (by simpa only [abs_of_pos P.retentions.2.1] using P.retentions.2.2)
    (ne_of_gt D.scale_positive)
  exact h.congr (fun j ↦ (D.probability_eq j).symm)

omit [IsProbabilityMeasure μ] in
theorem increasing (h : initial < P.gain*payoffGap) (j : ℕ) :
    D.probability j < D.probability (j+1) := by
  rw [D.probability_eq, D.probability_eq]
  exact scalar_response_increases P.retentions.2.1 P.retentions.2.2 h D.scale_positive j

def RateLaw : Prop :=
  (0 < P.gain) ∧
  (0 < P.rhoMinus (C := Fin 2) ∧ P.rhoMinus (C := Fin 2) < 1) ∧
  (∀ j, HasLaw (D.contrast j) (gaussianReal (D.mean j) (contrastVariance P)) μ) ∧
  (∀ j, D.probability j=A617Market.normalCDF (D.mean j/D.scale)) ∧
  (∀ j, |D.probability j-D.limitProbability| ≤
    (Real.sqrt (2*Real.pi))⁻¹/D.scale * |initial-P.gain*payoffGap| *
      P.rhoMinus (C := Fin 2)^j) ∧
  Tendsto D.probability atTop (𝓝 D.limitProbability) ∧
  (initial < P.gain*payoffGap → ∀ j, D.probability j < D.probability (j+1))

omit [IsProbabilityMeasure μ] in
theorem rate_law : D.RateLaw :=
  ⟨P.gain_positive,P.retentions.2,D.law,D.probability_eq,D.rate,D.convergence,D.increasing⟩

omit [IsProbabilityMeasure μ] in
theorem continuation (low stop high θ : ℝ) (order : low < stop ∧ stop < high)
    (gap : payoffGap=continuationGap low stop high θ) :
    (0 < payoffGap ↔ (stop-low)/(high-low) < θ) ∧
    (0 < payoffGap → 1/2 < D.limitProbability) := by
  constructor
  · rw [gap]
    exact continuation_threshold (order.1.trans order.2)
  · intro hp
    exact passing_majority D.scale_positive (mul_pos P.gain_positive hp)

end ScalarComparison
end
end MindFormal.A695GamesRoles
