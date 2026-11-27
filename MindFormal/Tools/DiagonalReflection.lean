import MindFormal.Tools.PredictableAgreement
set_option linter.style.header false

/-!
Changes of coordinates for the ordinary product reflection and its stochastic equation.
The diagonal fixes the reflected coordinates and retains every Brownian source.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A coordinatewise linear change of units. -/
def diagonalMap (a : I → ℝ) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ a i • ContinuousLinearMap.proj i

/-- The same change of units on every source in each amplitude row. -/
def diagonalRows (a : I → ℝ) : (I → J → ℝ) →L[ℝ] (I → J → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ a i • ContinuousLinearMap.proj i

omit [Fintype I] [Fintype J] in
/-- Coordinate evaluation of the diagonal state map. -/
@[simp] theorem diagonalMap_apply (a : I → ℝ) (x : I → ℝ) (i : I) :
    diagonalMap a x i = a i * x i := rfl

omit [Fintype I] [Fintype J] in
/-- Coordinate evaluation of the diagonal amplitude map. -/
@[simp] theorem diagonalRows_apply (a : I → ℝ) (x : I → J → ℝ) (i : I) (j : J) :
    diagonalRows a x i j = a i * x i j := rfl

omit [Fintype I] [Fintype J] in
/-- The unit diagonal is the identity on states. -/
@[simp] theorem diagonalMap_one (x : I → ℝ) : diagonalMap (fun _ ↦ 1) x = x := by
  ext i
  simp

omit [Fintype I] [Fintype J] in
/-- The unit diagonal is the identity on the entire amplitude matrix. -/
@[simp] theorem diagonalRows_one (x : I → J → ℝ) : diagonalRows (fun _ ↦ 1) x = x := by
  ext i j
  simp

omit [Fintype J] in
/-- Nonzero coordinate factors give an invertible continuous linear map. -/
def diagonalEquiv (a : I → ℝ) (ha : ∀ i, a i ≠ 0) : (I → ℝ) ≃L[ℝ] (I → ℝ) where
  toLinearEquiv :=
    { (diagonalMap a).toLinearMap with
      invFun := diagonalMap fun i ↦ (a i)⁻¹
      left_inv := by intro x; ext i; simp [ha]
      right_inv := by intro x; ext i; simp [ha] }
  continuous_toFun := (diagonalMap a).continuous
  continuous_invFun := (diagonalMap fun i ↦ (a i)⁻¹).continuous

omit [Fintype I] [Fintype J] in
/-- A diagonal that fixes each reflected coordinate commutes with product reflection. -/
theorem productReflection_diagonal (a : I → ℝ) (mask : I → Bool)
    (ha : ∀ i, mask i = true → a i = 1) {H : ℝ}
    (p : C(HorizonTime H, I → ℝ)) (t : HorizonTime H) :
    productReflection mask ((⟨diagonalMap a, (diagonalMap a).continuous⟩ :
      C(I → ℝ, I → ℝ)).comp p) t =
      diagonalMap a (productReflection mask p t) := by
  funext i
  cases hi : mask i
  · simp [productReflection, hi, pathCoordinate]
  · have he : pathCoordinate ((⟨diagonalMap a, (diagonalMap a).continuous⟩ :
        C(I → ℝ, I → ℝ)).comp p) i =
        pathCoordinate p i := by ext s; simp [pathCoordinate, ha i hi]
    simp [productReflection, hi, he, ha i hi]

omit [Fintype J] in
/-- The whole reflected path commutes with the diagonal on continuous inputs. -/
theorem reflectPath_diagonal (a : I → ℝ) (mask : I → Bool)
    (ha : ∀ i, mask i = true → a i = 1) (T : ℝ≥0)
    {p : ℝ≥0 → I → ℝ} (hp : Continuous p) (t : ℝ≥0) :
    reflectPath (.floor mask) T (fun s ↦ diagonalMap a (p s)) t =
      diagonalMap a (reflectPath (.floor mask) T p t) := by
  have hp' : Continuous (fun s ↦ diagonalMap a (p s)) := (diagonalMap a).continuous.comp hp
  rw [reflectPath_of_continuous _ _ hp',
    reflectPath_of_continuous _ _ hp]
  exact productReflection_diagonal a mask ha (toHorizon T p hp) _

namespace ItoFiltration.LocalCoeff

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The coefficients after an invertible diagonal change of state units. -/
def diagonal (c : LocalCoeff ℱ I J) (a : I → ℝ) : LocalCoeff ℱ I J where
  drift z x := diagonalMap a (c.drift z (diagonalMap (fun i ↦ (a i)⁻¹) x))
  amp z x := diagonalRows a (c.amp z (diagonalMap (fun i ↦ (a i)⁻¹) x))
  drift_meas x := (diagonalMap a).continuous.comp_stronglyMeasurable (c.drift_meas _)
  amp_meas x := (diagonalRows a).continuous.comp_stronglyMeasurable (c.amp_meas _)
  lip R := (‖diagonalMap a‖₊ + ‖diagonalRows (J := J) a‖₊) *
    c.lip (‖diagonalMap (fun i ↦ (a i)⁻¹)‖₊ * R) * ‖diagonalMap (fun i ↦ (a i)⁻¹)‖₊
  drift_lip R z := by
    let D := diagonalMap fun i ↦ (a i)⁻¹
    have hm : MapsTo D (Metric.closedBall 0 R) (Metric.closedBall 0 (‖D‖₊ * R : ℝ≥0)) := by
      intro x hx
      rw [mem_closedBall_zero_iff] at hx ⊢
      exact (D.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    exact ((diagonalMap a).lipschitzWith.weaken (le_add_right le_rfl)).comp_lipschitzOnWith
      ((c.drift_lip _ z).comp D.lipschitzWith.lipschitzOnWith hm) |>.weaken
        (by simp only [mul_assoc]; exact le_rfl)
  amp_lip R z := by
    let D := diagonalMap fun i ↦ (a i)⁻¹
    have hm : MapsTo D (Metric.closedBall 0 R) (Metric.closedBall 0 (‖D‖₊ * R : ℝ≥0)) := by
      intro x hx
      rw [mem_closedBall_zero_iff] at hx ⊢
      exact (D.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    exact ((diagonalRows (J := J) a).lipschitzWith.weaken (le_add_left le_rfl)).comp_lipschitzOnWith
      ((c.amp_lip _ z).comp D.lipschitzWith.lipschitzOnWith hm) |>.weaken
        (by simp only [mul_assoc]; exact le_rfl)
  K := (‖diagonalMap a‖₊ + ‖diagonalRows (J := J) a‖₊) * c.K *
    (1 + ‖diagonalMap (fun i ↦ (a i)⁻¹)‖₊)
  drift_growth z x := by
    have h := (diagonalMap a).le_opNorm (c.drift z (diagonalMap (fun i ↦ (a i)⁻¹) x))
    have hc := c.drift_growth z (diagonalMap (fun i ↦ (a i)⁻¹) x)
    have hd := (diagonalMap (fun i ↦ (a i)⁻¹)).le_opNorm x
    push_cast
    calc
      _ ≤ ‖diagonalMap a‖ * (c.K * (1 + ‖diagonalMap (fun i ↦ (a i)⁻¹) x‖)) :=
        h.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
      _ ≤ (‖diagonalMap a‖ + ‖diagonalRows (J := J) a‖) * c.K *
          (1 + ‖diagonalMap (fun i ↦ (a i)⁻¹)‖) * (1 + ‖x‖) := by
        rw [← mul_assoc, mul_assoc (_ * (c.K : ℝ))]
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) c.K.coe_nonneg
        · nlinarith [norm_nonneg (diagonalMap (fun i ↦ (a i)⁻¹)), norm_nonneg x]
        · positivity
        · positivity
  amp_growth z x := by
    have h := (diagonalRows (J := J) a).le_opNorm (c.amp z (diagonalMap (fun i ↦ (a i)⁻¹) x))
    have hc := c.amp_growth z (diagonalMap (fun i ↦ (a i)⁻¹) x)
    have hd := (diagonalMap (fun i ↦ (a i)⁻¹)).le_opNorm x
    push_cast
    calc
      _ ≤ ‖diagonalRows (J := J) a‖ * (c.K * (1 + ‖diagonalMap (fun i ↦ (a i)⁻¹) x‖)) :=
        h.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
      _ ≤ (‖diagonalMap a‖ + ‖diagonalRows (J := J) a‖) * c.K *
          (1 + ‖diagonalMap (fun i ↦ (a i)⁻¹)‖) * (1 + ‖x‖) := by
        rw [← mul_assoc, mul_assoc (_ * (c.K : ℝ))]
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) c.K.coe_nonneg
        · nlinarith [norm_nonneg (diagonalMap (fun i ↦ (a i)⁻¹)), norm_nonneg x]
        · positivity
        · positivity

/-- An invertible diagonal commuting with a path reflection carries a solution
to the conjugated equation, retaining all Brownian sources and cross-loadings. -/
theorem isSolution_diagonal_of_commutes [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (c : LocalCoeff ℱ I J) {T : ℝ≥0} (a : I → ℝ) (ha : ∀ i, a i ≠ 0)
    (R : PathReflection I)
    (hR : ∀ (p : ℝ≥0 → I → ℝ), Continuous p → ∀ t,
      reflectPath R T (fun s ↦ diagonalMap a (p s)) t = diagonalMap a (reflectPath R T p t))
    {x₀ : Ω → I → ℝ} {Z : ℝ≥0 → Ω → I → ℝ}
    (hZ : c.IsSolution (μ := μ) (T := T) B R x₀ Z) :
    (c.diagonal a).IsSolution (μ := μ) (T := T) B R
      (fun ω ↦ diagonalMap a (x₀ ω)) (fun t ω ↦ diagonalMap a (Z t ω)) := by
  obtain ⟨hc, had, hm, he⟩ := hZ
  let D := diagonalMap a
  have hm' := D.comp_memLp' hm
  refine ⟨fun ω ↦ D.continuous.comp (hc ω),
    fun t ↦ D.continuous.comp_stronglyMeasurable (had t), hm', ?_⟩
  set X := hm.toLp _
  set X' := hm'.toLp _
  have hinv : ∀ᵐ z ∂(predMeasure ℱ μ T),
      diagonalMap (fun i ↦ (a i)⁻¹) (X' z) = X z := by
    filter_upwards [hm.coeFn_toLp, hm'.coeFn_toLp] with z h h'
    rw [h, h']
    ext i
    simp [D, ha]
  have hd : ∀ᵐ z ∂(predMeasure ℱ μ T),
      (c.diagonal a).drift z (X' z) = D (c.drift z (X z)) := by
    filter_upwards [hinv] with z hz
    simp only [diagonal, hz, D]
  have hsec := ae_ae_of_ae_predMeasure (ℱ := ℱ)
    (((c.diagonal a).stronglyMeasurable_drift
      (Lp.stronglyMeasurable X').measurable).measurableSet_eq_fun
        (D.continuous.comp_stronglyMeasurable
          (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable))) hd
  have hamp (i : I) : (c.diagonal a).ampLp X' i = fun j ↦ a i • c.ampLp X i j := by
    funext j
    apply Lp.ext
    filter_upwards [(c.diagonal a).coeFn_ampLp X' i j, c.coeFn_ampLp X i j,
      Lp.coeFn_smul (a i) (c.ampLp X i j), hinv] with z h1 h2 h3 hz
    rw [h1, h3, Pi.smul_apply, h2]
    simp [diagonal, hz]
  have hint (i : I) : ∀ᵐ ω ∂μ, ∀ t,
      itoVecCont B T ((c.diagonal a).ampLp X' i) t ω =
        a i * itoVecCont B T (c.ampLp X i) t ω := by
    rw [hamp]
    simpa using itoVecCont_linear (I := Unit) hB T (fun _ ↦ c.ampLp X i) (fun _ ↦ a i)
  have hfree : ∀ᵐ ω ∂μ, ∀ t,
      (c.diagonal a).freePath B (fun ω ↦ D (x₀ ω)) X' t ω =
        D (c.freePath B x₀ X t ω) := by
    filter_upwards [hsec, ae_all_iff.mpr hint,
      ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two)] with ω hd' hi hb t
    have hsub : Ioc 0 (min t T) ⊆ Ioc 0 T := Ioc_subset_Ioc_right (min_le_right t T)
    have hdi : driftPath (fun z ↦ (c.diagonal a).drift z (X' z)) T t ω =
        D (driftPath (fun z ↦ c.drift z (X z)) T t ω) := by
      unfold driftPath
      exact (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hd')).trans
        (D.integral_comp_comm (hb.mono_set hsub))
    simp only [freePath, hdi, map_add]
    funext i
    simp only [Pi.add_apply, D, diagonalMap_apply, hi i t]
  filter_upwards [he, hfree, c.continuous_freePath hB x₀ X] with ω hZ hF hp t
  rw [hZ t]
  change D (reflectPath R T (fun s ↦ c.freePath B x₀ X s ω) t) =
    reflectPath R T
      (fun s ↦ (c.diagonal a).freePath B (fun ω ↦ D (x₀ ω)) X' s ω) t
  rw [show (fun s ↦ (c.diagonal a).freePath B (fun ω ↦ D (x₀ ω)) X' s ω) =
    (fun s ↦ D (c.freePath B x₀ X s ω)) from funext hF]
  exact (hR _ hp t).symm

/-- A diagonal fixing the floor-reflected coordinates carries a solution to
the conjugated coefficients from the image start, on the same Brownian noise. -/
theorem isSolution_diagonal [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (c : LocalCoeff ℱ I J) {T : ℝ≥0} (a : I → ℝ) (ha : ∀ i, a i ≠ 0)
    (mask : I → Bool) (hfix : ∀ i, mask i = true → a i = 1)
    {x₀ : Ω → I → ℝ} {Z : ℝ≥0 → Ω → I → ℝ}
    (hZ : c.IsSolution (μ := μ) (T := T) B (.floor mask) x₀ Z) :
    (c.diagonal a).IsSolution (μ := μ) (T := T) B (.floor mask)
      (fun ω ↦ diagonalMap a (x₀ ω)) (fun t ω ↦ diagonalMap a (Z t ω)) :=
  isSolution_diagonal_of_commutes hB c a ha (.floor mask)
    (fun _ hp t ↦ reflectPath_diagonal a mask hfix T hp t) hZ

/-- Rewriting equal filtrations does not change a coefficient's drift. -/
theorem cast_drift {ℱ' : Filtration ℝ≥0 mΩ} (h : ℱ' = ℱ) (c : LocalCoeff ℱ' I J)
    (z : ℝ≥0 × Ω) (x : I → ℝ) : (h ▸ c).drift z x = c.drift z x := by
  subst ℱ'
  rfl

/-- Rewriting equal filtrations does not change a coefficient's amplitude. -/
theorem cast_amp {ℱ' : Filtration ℝ≥0 mΩ} (h : ℱ' = ℱ) (c : LocalCoeff ℱ' I J)
    (z : ℝ≥0 × Ω) (x : I → ℝ) : (h ▸ c).amp z x = c.amp z x := by
  subst ℱ'
  rfl

/-- The solution predicate is unchanged by rewriting an equal filtration. -/
theorem cast_isSolution [IsProbabilityMeasure μ] {ℱ' : Filtration ℝ≥0 mΩ}
    (h : ℱ' = ℱ) (c : LocalCoeff ℱ' I J) {T : ℝ≥0} (R : PathReflection I)
    (x₀ : Ω → I → ℝ) (Z : ℝ≥0 → Ω → I → ℝ) :
    (h ▸ c).IsSolution (μ := μ) (T := T) B R x₀ Z ↔
      c.IsSolution (μ := μ) (T := T) B R x₀ Z := by
  subst ℱ'
  rfl

end ItoFiltration.LocalCoeff
end
end MindFormal
