import MindFormal.Chapters.Ch15.GaussianAllocation
import MindFormal.Chapters.Ch15.MatchedPrice
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal
open ItoFiltration
attribute [local instance] Classical.propDecidable

theorem sole_qualified_release {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {r H : ℝ} (search : NativeSearch guard score r H) (hr : r ≤ H) (assent : Fin N)
    (hq : 0 ≤ guard r assent) (others : ∀ j, j ≠ assent → guard r j < 0) :
    search.event = some (r,assent) := by
  apply (native_release_iff search hr assent).mpr
  refine ⟨hq, ?_, ?_⟩
  · intro j hj
    have he : j = assent := by
      by_contra hn
      exact (not_lt_of_ge hj) (others j hn)
    subst j; exact le_rfl
  · intro j hj _
    have he : j = assent := by
      by_contra hn
      exact (not_lt_of_ge hj) (others j hn)
    subst j; exact le_rfl

/-- An identified Gaussian score at a native qualified release. Ties have
zero mass, so the fixed priority remains arbitrary. -/
theorem gaussian_release_chance {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    {N : ℕ} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) mu) (hv : v ≠ 0)
    (guard score : Ω → ℝ → Fin N → ℝ) (r H : ℝ)
    (search : ∀ z, NativeSearch (guard z) (score z) r H) (hr : r ≤ H)
    (good money : Fin N) (hg : ∀ z, 0 ≤ guard z r good)
    (hm : ∀ z, 0 ≤ guard z r money)
    (others : ∀ z j, j ≠ good → j ≠ money → guard z r j < 0)
    (calibrated : ∀ z, score z r good - score z r money = X z) :
    mu.real {z | (search z).event = some (r,good)} = normalCDF (m / Real.sqrt v) := by
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have hn : ∀ᵐ z ∂mu, X z ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change mu (X ⁻¹' {0}) = 0
    exact (hX.measure_eq (measurableSet_singleton (0 : ℝ))).trans (measure_singleton 0)
  have he : {z | (search z).event = some (r,good)} =ᵐ[mu] {z | 0 < X z} := by
    filter_upwards [hn] with z hn
    simp only [qualified_pair_release (search z) hr good money
      (hg z) (hm z) (others z), calibrated z, hn, false_and, or_false]
  rw [measureReal_congr he]
  exact gaussian_positive_chance hX hv

/-- The qualified native Gaussian price read has its half-probability
crossing at the constructed affine zero. Neither a median nor a Gaussian
law is supplied: the law comes from the declared deterministic loadings. -/
theorem gaussian_price_median {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {mu : Measure Ω} [IsProbabilityMeasure mu]
    {filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration mu filtration B) (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H)))
    (hv : 0 < ∑ j, ‖f j‖ ^ 2) (p0 intercept : ℝ) {slope : ℝ} (hs : 0 < slope) {K : ℕ} (price : Fin K
      → ℝ)
    {N : ℕ} (good money : Fin N)
    (guard score : Fin K → Ω → ℝ → Fin N → ℝ) (r deadline : Fin K → ℝ)
    (search : ∀ p z, NativeSearch (guard p z) (score p z) (r p) (deadline p))
    (hr : ∀ p, r p ≤ deadline p)
    (hg : ∀ p z, 0 ≤ guard p z (r p) good) (hm : ∀ p z, 0 ≤ guard p z (r p) money)
    (others : ∀ p z j, j ≠ good → j ≠ money → guard p z (r p) j < 0)
    (calibrated : ∀ p z, score p z (r p) good - score p z (r p) money =
      intercept - slope * (price p - p0) +
        itoVec hB H (fun j ↦ deterministicLp H (f j)) z) :
    (∀ p, mu.real {z | (search p z).event = some (r p,good)} =
      normalCDF ((intercept - slope * (price p - p0)) / Real.sqrt (∑ j, ‖f j‖ ^ 2))) ∧
    (∀ p, mu.real {z | (search p z).event = some (r p,good)} = 1/2 ↔
      price p = affinePriceZero p0 intercept slope) := by
  have hl (p : Fin K) := gaussianReal_const_add (itoVec_deterministic_hasLaw hB H f)
    (intercept - slope * (price p - p0))
  simp only [zero_add] at hl
  have hc (p : Fin K) := gaussian_release_chance (hl p)
    (ne_of_gt (Real.toNNReal_pos.mpr hv)) (guard p) (score p) (r p) (deadline p)
      (search p) (hr p) good money (hg p) (hm p) (others p) (calibrated p)
  constructor
  · intro p
    simpa only [Real.coe_toNNReal _ hv.le] using hc p
  · intro p
    rw [hc p, ← normalCDF_zero, normalCDF_strictMono.injective.eq_iff]
    have hsd : Real.sqrt (Real.toNNReal (∑ j, ‖f j‖ ^ 2) : ℝ) ≠ 0 := by
      rw [Real.coe_toNNReal _ hv.le]
      exact (Real.sqrt_pos.mpr hv).ne'
    rw [div_eq_zero_iff, or_iff_left hsd]
    exact (affine_price_zero hs).2.1 (price p)

/-- Both native Gaussian median crossings are derived on the same ground;
cancellation and reversal follow from their complete signed intercept sum. -/
theorem paired_gaussian_medians {Ω J A : Type*} [MeasurableSpace Ω] [Fintype J] [Fintype A]
    {mu : Measure Ω} [IsProbabilityMeasure mu]
    {filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration mu filtration B) (H : ℝ≥0)
    (f : Bool → J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H)))
    (hv : ∀ o, 0 < ∑ j, ‖f o j‖ ^ 2)
    (p0 : ℝ) (dx : Bool → ℝ) (ell : A → ℝ) (forecast : Bool → A → ℝ)
    {slope : ℝ} (hs : 0 < slope) {K : ℕ} (price : Fin K → ℝ) {N : ℕ} (good money : Fin N)
    (guard score : Bool → Fin K → Ω → ℝ → Fin N → ℝ) (r deadline : Bool → Fin K → ℝ)
    (search : ∀ o p z, NativeSearch (guard o p z) (score o p z) (r o p) (deadline o p))
    (hr : ∀ o p, r o p ≤ deadline o p)
    (hg : ∀ o p z, 0 ≤ guard o p z (r o p) good)
    (hm : ∀ o p z, 0 ≤ guard o p z (r o p) money)
    (others : ∀ o p z j, j ≠ good → j ≠ money → guard o p z (r o p) j < 0)
    (calibrated : ∀ o p z, score o p z (r o p) good - score o p z (r o p) money =
      dx o + (∑ a, ell a * forecast o a) - slope * (price p - p0) +
        itoVec hB H (fun j ↦ deterministicLp H (f o j)) z) :
    let cutoff := fun o ↦ affinePriceZero p0 (dx o + ∑ a, ell a * forecast o a) slope
    let signed := dx true - dx false + ∑ a, ell a * (forecast true a - forecast false a)
    (∀ o p, mu.real {z | (search o p z).event = some (r o p,good)} = 1/2 ↔
      price p = cutoff o) ∧
    cutoff true - cutoff false = signed / slope ∧
    (cutoff true - cutoff false = 0 ↔ signed = 0) ∧
    (0 < cutoff true - cutoff false ↔ 0 < signed) ∧
    (cutoff true - cutoff false < 0 ↔ signed < 0) := by
  intro cutoff signed
  have hm (o : Bool) := gaussian_price_median hB H (f o) (hv o) p0
    (dx o + ∑ a, ell a * forecast o a) hs price good money (guard o) (score o)
      (r o) (deadline o) (search o) (hr o) (hg o) (hm o) (others o) (calibrated o)
  have hsign := matched_price_sign p0 (dx true) (dx false) ell
    (forecast true) (forecast false) hs
  exact ⟨fun o ↦ (hm o).2, matched_price_gap p0 slope (dx true) (dx false) ell
    (forecast true) (forecast false), hsign.2.1, hsign.1, hsign.2.2⟩

/-- Integration of the implemented two-price mark, including null-measurable
native events. This is scalar integration, not another settlement interface. -/
theorem implemented_two_price_mean {Ω : Type*} [MeasurableSpace Ω]
    {mu : Measure Ω} [IsProbabilityMeasure mu] {A : Set Ω}
    (hA : NullMeasurableSet A mu) (low high : ℝ) :
    (∫ z, (if z ∈ A then high else low) ∂mu) =
      low * (1 - mu.real A) + high * mu.real A := by
  classical
  have he : (fun z ↦ if z ∈ A then high else low) =
      (fun _ : Ω ↦ low) + A.indicator (fun _ ↦ high - low) := by
    funext z
    by_cases hz : z ∈ A <;> simp [hz]
  rw [he]
  change (∫ z, low + A.indicator (fun _ ↦ high - low) z ∂mu) = _
  rw [integral_add (integrable_const low)
    ((integrable_const (high - low)).indicator₀ hA), integral_const,
    integral_indicator₀ hA, setIntegral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  ring

/-- IX2.3. Both opening comparisons use their own deterministic Gaussian
loadings on the joint ground. Uniform native assent margins are the named
common continuation: its marks, and both counteroffer chances, are derived. -/
theorem gaussian_settlement_difference {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {mu : Measure Ω} [IsProbabilityMeasure mu]
    {filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration mu filtration B) (H : ℝ≥0)
    (f : Bool → J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H))) (m : Bool → ℝ)
    (hv : ∀ o, 0 < ∑ j, ‖f o j‖ ^ 2)
    {N : ℕ} (good money assent : Fin N) (low high : ℝ)
    (guard score : Bool → Ω → ℝ → Fin N → ℝ) (r deadline : Bool → ℝ)
    (search : ∀ o z, NativeSearch (guard o z) (score o z) (r o) (deadline o))
    (hr : ∀ o, r o ≤ deadline o)
    (hg : ∀ o z, 0 ≤ guard o z (r o) good) (hm : ∀ o z, 0 ≤ guard o z (r o) money)
    (others : ∀ o z j, j ≠ good → j ≠ money → guard o z (r o) j < 0)
    (calibrated : ∀ o z, score o z (r o) good - score o z (r o) money =
      m o + itoVec hB H (fun j ↦ deterministicLp H (f o j)) z)
    (ag ascore : Bool → Bool → Ω → ℝ → Fin N → ℝ) (ar ah : Bool → Bool → ℝ)
    (asearch : ∀ o quote z,
      NativeSearch (ag o quote z) (ascore o quote z) (ar o quote) (ah o quote))
    (ahr : ∀ o quote, ar o quote ≤ ah o quote)
    (aq : ∀ o quote z, 0 ≤ ag o quote z (ar o quote) assent)
    (ao : ∀ o quote z j, j ≠ assent → ag o quote z (ar o quote) j < 0) :
    let chance := fun o ↦ mu.real {z | (search o z).event = some (r o,good)}
    let meanPrice := fun o ↦ low * (1 - chance o) + high * chance o
    (∀ o z, (search o z).event = some (r o,good) ∨
      (search o z).event = some (r o,money)) ∧
    (∀ o quote z, (asearch o quote z).event = some (ar o quote,assent)) ∧
    (∀ o, chance o = normalCDF (m o / Real.sqrt (∑ j, ‖f o j‖ ^ 2))) ∧
    (∀ o, (∫ z, (if (search o z).event = some (r o,good) then high else low) ∂mu) =
      meanPrice o) ∧
    (∀ o, meanPrice o = low + (high - low) *
      normalCDF (m o / Real.sqrt (∑ j, ‖f o j‖ ^ 2))) ∧
    meanPrice true - meanPrice false = (high - low) *
      (normalCDF (m true / Real.sqrt (∑ j, ‖f true j‖ ^ 2)) -
        normalCDF (m false / Real.sqrt (∑ j, ‖f false j‖ ^ 2))) := by
  intro chance meanPrice
  have hc (o : Bool) : chance o = normalCDF (m o / Real.sqrt (∑ j, ‖f o j‖ ^ 2)) := by
    have hX := gaussianReal_const_add (itoVec_deterministic_hasLaw hB H (f o)) (m o)
    simp only [zero_add] at hX
    have h := gaussian_release_chance hX (ne_of_gt (Real.toNNReal_pos.mpr (hv o)))
      (guard o) (score o) (r o) (deadline o) (search o) (hr o) good money
        (hg o) (hm o) (others o) (calibrated o)
    simpa only [Real.coe_toNNReal _ (hv o).le] using h
  have hp (o : Bool) : meanPrice o = low + (high - low) *
      normalCDF (m o / Real.sqrt (∑ j, ‖f o j‖ ^ 2)) := by
    dsimp only [meanPrice]
    rw [hc o]
    ring
  refine ⟨fun o z ↦ qualified_pair_partition (search o z) (hr o) good money
    (hg o z) (hm o z) (others o z),
    fun o quote z ↦ sole_qualified_release (asearch o quote z) (ahr o quote)
      assent (aq o quote z) (ao o quote z), hc, ?_, hp, ?_⟩
  · intro o
    let X := fun z ↦ m o + itoVec hB H (fun j ↦ deterministicLp H (f o j)) z
    have hX := gaussianReal_const_add (itoVec_deterministic_hasLaw hB H (f o)) (m o)
    have hborel : MeasurableSet {x : ℝ | 0 < x ∨ (x = 0 ∧ good ≤ money)} := by
      by_cases h : good ≤ money
      · have he : {x : ℝ | 0 < x ∨ (x = 0 ∧ good ≤ money)} = Ioi 0 ∪ {0} := by
          ext x
          simp only [Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff,
            Set.mem_ofPred_eq, h, and_true]
        rw [he]
        exact measurableSet_Ioi.union (measurableSet_singleton _)
      · have he : {x : ℝ | 0 < x ∨ (x = 0 ∧ good ≤ money)} = Ioi 0 := by
          ext x
          simp [h]
        rw [he]
        exact measurableSet_Ioi
    have he : {z | (search o z).event = some (r o,good)} =
        X ⁻¹' {x : ℝ | 0 < x ∨ (x = 0 ∧ good ≤ money)} := by
      ext z
      simpa only [Set.mem_ofPred_eq, Set.mem_preimage, X, calibrated] using
        qualified_pair_release (search o z) (hr o) good money
          (hg o z) (hm o z) (others o z)
    have hmean := implemented_two_price_mean
      (he ▸ hX.aemeasurable.nullMeasurable hborel) low high
    convert hmean using 1
    congr 1
    funext z
    by_cases h : (search o z).event = some (r o,good) <;> simp [h]
  · rw [hp true, hp false]
    ring

end
end MindFormal.Transactions
