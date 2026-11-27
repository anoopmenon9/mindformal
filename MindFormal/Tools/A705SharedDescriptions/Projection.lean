import MindFormal.Tools.A641Practice.RecordRisk

set_option linter.style.header false
set_option linter.style.longLine false

/-! MT1.2, MT1.3 and MT1.5. The actual risk of an implemented estimate in a
closed available span of the actual record's square-integrable functions is
the sum of three orthogonal errors; nested available spans gain the squared
difference of their projections; and the exact linear gain of a partner's
features from what the recipient cannot recover is `bᵀ Γ† b`, with `Γ` the
(possibly singular) residualized feature covariance and `Γ†` its
Moore-Penrose pseudoinverse, built here from the spectral theorem. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open MeasureTheory Finset Matrix

section ThreeErrors
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- MT1.2: for an actual record `m`, a closed available span `V` of its
square-integrable functions and an implemented estimate in `V`, the risk is
the missing-information error, plus the unavailable-representation error,
plus the execution error. -/
theorem three_errors {m : MeasurableSpace Ω} (hm : m ≤ m₀) (Z est : Ω →₂[μ] ℝ)
    (V : Submodule ℝ (Ω →₂[μ] ℝ)) [V.HasOrthogonalProjection]
    (hV : V ≤ @lpMeas Ω ℝ ℝ _ _ _ m m₀ 2 μ) (hest : est ∈ V) :
    ‖Z - est‖ ^ 2 = ‖Z - A641Practice.recordPosterior hm Z‖ ^ 2 +
      ‖A641Practice.recordPosterior hm Z - V.starProjection Z‖ ^ 2 +
      ‖V.starProjection Z - est‖ ^ 2 := by
  set mF := A641Practice.recordPosterior hm Z
  have hr : AEStronglyMeasurable[m] est μ := by
    have := hV hest
    rwa [mem_lpMeas_iff_aestronglyMeasurable] at this
  have h1 := A641Practice.record_risk_decomposition hm Z est hr
  simp only [A641Practice.recordRisk, A641Practice.informationRisk,
    A641Practice.executionRisk] at h1
  -- Z - mF is orthogonal to V
  have horth : ∀ v ∈ V, inner ℝ (Z - mF) v = 0 := by
    intro v hv
    have hv' : AEStronglyMeasurable[m] v μ := by
      have := hV hv
      rwa [mem_lpMeas_iff_aestronglyMeasurable] at this
    have := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hm Z v hv'
    rw [inner_sub_left]
    exact sub_eq_zero.mpr this.symm
  have hPZ : V.starProjection Z = V.starProjection mF := by
    have : V.starProjection (Z - mF) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      exact (Submodule.mem_orthogonal' V _).mpr fun v hv ↦ horth v hv
    rw [map_sub, sub_eq_zero] at this
    exact this
  have ho : inner ℝ (mF - V.starProjection Z) (V.starProjection Z - est) = 0 := by
    rw [hPZ]
    exact Submodule.starProjection_inner_eq_zero mF _
      (V.sub_mem (V.starProjection_apply_mem mF) hest)
  have h2 := norm_add_sq_real (mF - V.starProjection Z) (V.starProjection Z - est)
  rw [ho, mul_zero, add_zero, sub_add_sub_cancel] at h2
  rw [h1, h2]; ring

/-- MT1.2 at a grown record with the same available span: the first two
errors still sum to the span's own projection error. -/
theorem record_growth_fixed_span {m : MeasurableSpace Ω} (hm : m ≤ m₀) (Z : Ω →₂[μ] ℝ)
    (V : Submodule ℝ (Ω →₂[μ] ℝ)) [V.HasOrthogonalProjection]
    (hV : V ≤ @lpMeas Ω ℝ ℝ _ _ _ m m₀ 2 μ) :
    ‖Z - A641Practice.recordPosterior hm Z‖ ^ 2 +
      ‖A641Practice.recordPosterior hm Z - V.starProjection Z‖ ^ 2 =
      ‖Z - V.starProjection Z‖ ^ 2 := by
  have := three_errors hm Z (V.starProjection Z) V hV (V.starProjection_apply_mem Z)
  rw [sub_self, norm_zero] at this
  linarith

end ThreeErrors

section Nested
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- MT1.3: for genuinely nested available spans the gain is the squared
difference of the projections, nonnegative, strict exactly when the added
projection is nonzero. -/
theorem nested_gain (K₀ K₁ : Submodule ℝ E) [K₀.HasOrthogonalProjection]
    [K₁.HasOrthogonalProjection] (h : K₀ ≤ K₁) (Z : E) :
    ‖Z - K₀.starProjection Z‖ ^ 2 - ‖Z - K₁.starProjection Z‖ ^ 2 =
        ‖K₁.starProjection Z - K₀.starProjection Z‖ ^ 2 ∧
      0 ≤ ‖Z - K₀.starProjection Z‖ ^ 2 - ‖Z - K₁.starProjection Z‖ ^ 2 ∧
      (0 < ‖Z - K₀.starProjection Z‖ ^ 2 - ‖Z - K₁.starProjection Z‖ ^ 2 ↔
        K₁.starProjection Z ≠ K₀.starProjection Z) := by
  have ho : inner ℝ (Z - K₁.starProjection Z) (K₁.starProjection Z - K₀.starProjection Z) = 0 :=
    Submodule.starProjection_inner_eq_zero Z _
      (K₁.sub_mem (K₁.starProjection_apply_mem Z) (h (K₀.starProjection_apply_mem Z)))
  have h2 := norm_add_sq_real (Z - K₁.starProjection Z) (K₁.starProjection Z - K₀.starProjection Z)
  rw [ho, mul_zero, add_zero, sub_add_sub_cancel] at h2
  have he : ‖Z - K₀.starProjection Z‖ ^ 2 - ‖Z - K₁.starProjection Z‖ ^ 2 =
      ‖K₁.starProjection Z - K₀.starProjection Z‖ ^ 2 := by linarith
  refine ⟨he, he ▸ sq_nonneg _, ?_⟩
  rw [he, sq_pos_iff, norm_ne_zero_iff, sub_ne_zero]

end Nested

section Pseudoinverse
variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The Moore-Penrose pseudoinverse of a symmetric real matrix, from its
spectral decomposition: invert the nonzero eigenvalues, keep zero at zero. -/
def symPinv (A : Matrix k k ℝ) (hA : A.IsHermitian) : Matrix k k ℝ :=
  Unitary.conjStarAlgAut ℝ (Matrix k k ℝ) hA.eigenvectorUnitary
    (Matrix.diagonal fun i ↦ (hA.eigenvalues i)⁻¹)

theorem spectral_real {A : Matrix k k ℝ} (hA : A.IsHermitian) :
    A = Unitary.conjStarAlgAut ℝ (Matrix k k ℝ) hA.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ hA.eigenvalues i) := by
  conv_lhs => rw [hA.spectral_theorem]
  rfl

/-- The four Penrose equations. -/
theorem symPinv_penrose {A : Matrix k k ℝ} (hA : A.IsHermitian) :
    A * symPinv A hA * A = A ∧ symPinv A hA * A * symPinv A hA = symPinv A hA ∧
      (A * symPinv A hA).transpose = A * symPinv A hA ∧
      (symPinv A hA * A).transpose = symPinv A hA * A := by
  set c := Unitary.conjStarAlgAut ℝ (Matrix k k ℝ) hA.eigenvectorUnitary
  set D : Matrix k k ℝ := Matrix.diagonal fun i ↦ hA.eigenvalues i
  set D' : Matrix k k ℝ := Matrix.diagonal fun i ↦ (hA.eigenvalues i)⁻¹
  have hAc : A = c D := spectral_real hA
  have hP : symPinv A hA = c D' := rfl
  have hDD : D * D' * D = D := by
    simp only [D, D', Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    by_cases h : hA.eigenvalues i = 0
    · simp [h]
    · field_simp
  have hD'D : D' * D * D' = D' := by
    simp only [D, D', Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    by_cases h : hA.eigenvalues i = 0
    · simp [h]
    · field_simp
  have hcomm : D * D' = D' * D := by
    simp only [D, D', Matrix.diagonal_mul_diagonal, mul_comm]
  have hsym : (D * D').transpose = D * D' := by
    simp only [D, D', Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]
  have hstar : ∀ M : Matrix k k ℝ, (c M).transpose = c M.transpose := by
    intro M
    have := map_star c M
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this.symm
  rw [hP, hAc, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hDD, hD'D]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [hstar, hsym]
  · rw [hstar, ← hcomm, hsym]

end Pseudoinverse

section LinearGain
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : Type*} [Fintype k]
  [DecidableEq k]

/-- The recipient-residualized partner features `h = (I - P_V) φ`. -/
def residFeature (V : Submodule ℝ E) [V.HasOrthogonalProjection] (φ : k → E) (a : k) : E :=
  φ a - V.starProjection (φ a)

/-- `Γ = E[h hᵀ]`. -/
def featureCov (V : Submodule ℝ E) [V.HasOrthogonalProjection] (φ : k → E) : Matrix k k ℝ :=
  fun a b ↦ inner ℝ (residFeature V φ a) (residFeature V φ b)

/-- `b = E[h (Z - P_V Z)]`. -/
def targetCov (V : Submodule ℝ E) [V.HasOrthogonalProjection] (φ : k → E) (Z : E) : k → ℝ :=
  fun a ↦ inner ℝ (residFeature V φ a) (Z - V.starProjection Z)

omit [Fintype k] [DecidableEq k] in
theorem featureCov_hermitian (V : Submodule ℝ E) [V.HasOrthogonalProjection] (φ : k → E) :
    (featureCov V φ).IsHermitian := by
  ext a b
  simp [featureCov, real_inner_comm]

/-- MT1.5's exact linear gain `bᵀ Γ† b`. -/
def linearGain (V : Submodule ℝ E) [V.HasOrthogonalProjection] (φ : k → E) (Z : E) : ℝ :=
  targetCov V φ Z ⬝ᵥ (symPinv (featureCov V φ) (featureCov_hermitian V φ) *ᵥ targetCov V φ Z)

/-- The attaining coefficients `Γ† b`. -/
def gainCoeff (V : Submodule ℝ E) [V.HasOrthogonalProjection] (φ : k → E) (Z : E) : k → ℝ :=
  symPinv (featureCov V φ) (featureCov_hermitian V φ) *ᵥ targetCov V φ Z

omit [DecidableEq k] in
theorem inner_sum_feature (V : Submodule ℝ E) [V.HasOrthogonalProjection] (φ : k → E)
    (d : k → ℝ) (a : k) :
    inner ℝ (residFeature V φ a) (∑ b, d b • residFeature V φ b) = (featureCov V φ *ᵥ d) a := by
  simp only [inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, featureCov, mul_comm]

omit [DecidableEq k] in
/-- `b` lies in the range of `Γ`, even when `Γ` is singular. -/
theorem targetCov_range (V : Submodule ℝ E) [V.HasOrthogonalProjection] (φ : k → E) (Z : E) :
    ∃ c : k → ℝ, featureCov V φ *ᵥ c = targetCov V φ Z := by
  set H := Submodule.span ℝ (Set.range (residFeature V φ))
  have : FiniteDimensional ℝ H := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : CompleteSpace H := FiniteDimensional.complete ℝ H
  set e := Z - V.starProjection Z
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (H.starProjection_apply_mem e)
  refine ⟨c, funext fun a ↦ ?_⟩
  rw [← inner_sum_feature, hc]
  have : inner ℝ (e - H.starProjection e) (residFeature V φ a) = 0 :=
    Submodule.starProjection_inner_eq_zero e _ (Submodule.subset_span ⟨a, rfl⟩)
  rw [inner_sub_left, sub_eq_zero] at this
  rw [real_inner_comm, ← this, real_inner_comm]
  rfl

theorem featureCov_gainCoeff (V : Submodule ℝ E) [V.HasOrthogonalProjection] (φ : k → E) (Z : E) :
    featureCov V φ *ᵥ gainCoeff V φ Z = targetCov V φ Z := by
  obtain ⟨c, hc⟩ := targetCov_range V φ Z
  have hp := (symPinv_penrose (featureCov_hermitian V φ)).1
  rw [gainCoeff, ← hc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hp]

/-- MT1.5: the additional error of coefficients `d` on the residualized
features, the attainment by `Γ† b` (which solves `Γ d = b`), the exact gain
`bᵀ Γ† b`, its sign, and the optimum over the recipient's span enlarged by
the partner's features. A feature already in the recipient's span has
`h = 0`. -/
theorem linear_gain (V : Submodule ℝ E) [V.HasOrthogonalProjection] (φ : k → E) (Z : E) :
    (∀ d : k → ℝ, ‖(Z - V.starProjection Z) - ∑ a, d a • residFeature V φ a‖ ^ 2 =
        ‖Z - V.starProjection Z‖ ^ 2 -
          (2 * (d ⬝ᵥ targetCov V φ Z) - d ⬝ᵥ (featureCov V φ *ᵥ d))) ∧
      featureCov V φ *ᵥ gainCoeff V φ Z = targetCov V φ Z ∧
      ‖(Z - V.starProjection Z) - ∑ a, gainCoeff V φ Z a • residFeature V φ a‖ ^ 2 =
        ‖Z - V.starProjection Z‖ ^ 2 - linearGain V φ Z ∧
      (∀ d : k → ℝ, ‖(Z - V.starProjection Z) - ∑ a, gainCoeff V φ Z a • residFeature V φ a‖ ^ 2 ≤
        ‖(Z - V.starProjection Z) - ∑ a, d a • residFeature V φ a‖ ^ 2) ∧
      0 ≤ linearGain V φ Z ∧ (0 < linearGain V φ Z ↔ targetCov V φ Z ≠ 0) ∧
      (∀ v ∈ V, ∀ d : k → ℝ, ‖Z - V.starProjection Z‖ ^ 2 - linearGain V φ Z ≤
        ‖Z - (v + ∑ a, d a • φ a)‖ ^ 2) ∧
      ‖Z - ((V.starProjection Z - ∑ a, gainCoeff V φ Z a • V.starProjection (φ a)) +
          ∑ a, gainCoeff V φ Z a • φ a)‖ ^ 2 = ‖Z - V.starProjection Z‖ ^ 2 - linearGain V φ Z ∧
      (∀ a, φ a ∈ V → residFeature V φ a = 0) := by
  set e := Z - V.starProjection Z
  set h := residFeature V φ
  set Γ := featureCov V φ
  set b := targetCov V φ Z
  set d₀ := gainCoeff V φ Z
  have hΓ := featureCov_gainCoeff V φ Z
  have hinner_e : ∀ d : k → ℝ, inner ℝ (∑ a, d a • h a) e = d ⬝ᵥ b := by
    intro d
    simp only [sum_inner, real_inner_smul_left, dotProduct, b, targetCov, h]
    rfl
  have hnorm : ∀ d : k → ℝ, ‖∑ a, d a • h a‖ ^ 2 = d ⬝ᵥ (Γ *ᵥ d) := by
    intro d
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [real_inner_smul_left, inner_sum_feature, dotProduct, Γ, h]
  have hexp : ∀ d : k → ℝ, ‖e - ∑ a, d a • h a‖ ^ 2 =
      ‖e‖ ^ 2 - (2 * (d ⬝ᵥ b) - d ⬝ᵥ (Γ *ᵥ d)) := by
    intro d
    rw [norm_sub_sq_real, real_inner_comm, hinner_e, hnorm]; ring
  -- e - u₀ is orthogonal to every residual feature
  have hperp : ∀ a, inner ℝ (h a) (e - ∑ c, d₀ c • h c) = 0 := by
    intro a
    rw [inner_sub_right, inner_sum_feature, hΓ]
    simp [targetCov, h, e]
  have hperp' : ∀ d : k → ℝ, inner ℝ (e - ∑ c, d₀ c • h c) (∑ c, d c • h c) = 0 := by
    intro d
    rw [inner_sum]
    exact sum_eq_zero fun c _ ↦ by rw [real_inner_smul_right, real_inner_comm, hperp, mul_zero]
  have hgain : linearGain V φ Z = d₀ ⬝ᵥ b := by
    rw [linearGain, dotProduct_comm]; rfl
  have hu₀ : ‖∑ c, d₀ c • h c‖ ^ 2 = d₀ ⬝ᵥ b := by rw [hnorm, hΓ]
  have hopt : ‖e - ∑ a, d₀ a • h a‖ ^ 2 = ‖e‖ ^ 2 - linearGain V φ Z := by
    rw [hexp, hΓ, hgain]; ring
  have hmin : ∀ d : k → ℝ, ‖e - ∑ a, d₀ a • h a‖ ^ 2 ≤ ‖e - ∑ a, d a • h a‖ ^ 2 := by
    intro d
    have hsplit : e - ∑ a, d a • h a = (e - ∑ a, d₀ a • h a) + ∑ a, (d₀ a - d a) • h a := by
      simp only [sub_smul, sum_sub_distrib]; abel
    rw [hsplit, norm_add_sq_real, hperp']
    nlinarith [sq_nonneg ‖∑ a, (d₀ a - d a) • h a‖]
  have hG0 : 0 ≤ linearGain V φ Z := by rw [hgain, ← hu₀]; exact sq_nonneg _
  have hGpos : 0 < linearGain V φ Z ↔ b ≠ 0 := by
    constructor
    · intro hpos hb
      rw [hgain, hb, dotProduct_zero] at hpos
      exact lt_irrefl _ hpos
    · intro hb
      rcases hG0.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        apply hb
        have hsq : ‖∑ c, d₀ c • h c‖ ^ 2 = 0 := by rw [hu₀, ← hgain, ← heq]
        have hu : ∑ c, d₀ c • h c = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq)
        funext a
        change targetCov V φ Z a = 0
        rw [← hΓ, ← inner_sum_feature, hu, inner_zero_right]
  have hhV : ∀ a, inner ℝ (h a) (V.starProjection Z) = 0 ∧ ∀ v ∈ V, inner ℝ (h a) v = 0 := by
    intro a
    refine ⟨Submodule.starProjection_inner_eq_zero (φ a) _ (V.starProjection_apply_mem Z),
      fun v hv ↦ Submodule.starProjection_inner_eq_zero (φ a) v hv⟩
  have hsum_perp : ∀ d : k → ℝ, ∀ v ∈ V, inner ℝ (e - ∑ a, d a • h a) v = 0 := by
    intro d v hv
    rw [inner_sub_left, sum_inner, Submodule.starProjection_inner_eq_zero Z v hv, zero_sub,
      neg_eq_zero]
    exact sum_eq_zero fun a _ ↦ by rw [real_inner_smul_left, (hhV a).2 v hv, mul_zero]
  have henlarged : ∀ v ∈ V, ∀ d : k → ℝ, ‖Z - (v + ∑ a, d a • φ a)‖ ^ 2 =
      ‖e - ∑ a, d a • h a‖ ^ 2 +
        ‖V.starProjection Z - (v + ∑ a, d a • V.starProjection (φ a))‖ ^ 2 := by
    intro v hv d
    have hmem : V.starProjection Z - (v + ∑ a, d a • V.starProjection (φ a)) ∈ V :=
      V.sub_mem (V.starProjection_apply_mem Z) (V.add_mem hv (V.sum_mem fun a _ ↦
        V.smul_mem _ (V.starProjection_apply_mem _)))
    have hsplit : Z - (v + ∑ a, d a • φ a) = (e - ∑ a, d a • h a) +
        (V.starProjection Z - (v + ∑ a, d a • V.starProjection (φ a))) := by
      simp only [e, h, residFeature, smul_sub, sum_sub_distrib]; abel
    rw [hsplit, norm_add_sq_real, hsum_perp d _ hmem]; ring
  refine ⟨hexp, hΓ, hopt, hmin, hG0, hGpos, fun v hv d ↦ ?_, ?_, fun a ha ↦ ?_⟩
  · rw [henlarged v hv d, ← hopt]
    exact le_add_of_le_of_nonneg (hmin d) (sq_nonneg _)
  · have hv : V.starProjection Z - ∑ a, d₀ a • V.starProjection (φ a) ∈ V :=
      V.sub_mem (V.starProjection_apply_mem Z) (V.sum_mem fun a _ ↦
        V.smul_mem _ (V.starProjection_apply_mem _))
    rw [henlarged _ hv d₀, ← hopt]
    simp
  · simp [h, residFeature, Submodule.starProjection_eq_self_iff.mpr ha]

/-- Private description difference alone supplies no positive gain: when the
target is already recoverable by the recipient, every partner feature family,
however different, has zero exact gain. -/
theorem no_gain_of_recoverable (V : Submodule ℝ E) [V.HasOrthogonalProjection] (φ : k → E)
    {Z : E} (hZ : Z ∈ V) : targetCov V φ Z = 0 ∧ linearGain V φ Z = 0 := by
  have he : Z - V.starProjection Z = 0 := by rw [Submodule.starProjection_eq_self_iff.mpr hZ, sub_self]
  have hb : targetCov V φ Z = 0 := by funext a; simp [targetCov, he]
  exact ⟨hb, by rw [linearGain, hb, zero_dotProduct]⟩

end LinearGain
end
end MindFormal.A705SharedDescriptions
