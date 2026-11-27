import MindFormal.Chapters.Ch15.EventError
import MindFormal.Chapters.Ch15.SettlementRead
import MindFormal.Tools.FiniteMargins
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The closed thin strip of an identified nondegenerate Gaussian. -/
theorem gaussian_strip_chance {Ω : Type*} [MeasurableSpace Ω]
    {mu : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) mu) (hv : v ≠ 0)
    {error : ℝ} (he : 0 ≤ error) :
    mu.real {z | |X z| ≤ error} =
      normalCDF ((error-m) / Real.sqrt v) -
        normalCDF ((-error-m) / Real.sqrt v) := by
  have hlow := gaussian_positive_chance
    (gaussianReal_const_sub (HasLaw.id (μ := gaussianReal m v)) (-error)) hv
  have hhigh := gaussian_positive_chance
    (gaussianReal_const_sub (HasLaw.id (μ := gaussianReal m v)) error) hv
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have hlo : {z : ℝ | 0 < -error-z} = Iio (-error) := by
    ext z
    change 0 < _ - z ↔ z < _
    exact sub_pos
  have hhi : {z : ℝ | 0 < error-z} = Iio error := by
    ext z
    change 0 < _ - z ↔ z < _
    exact sub_pos
  change (gaussianReal m v).real {z : ℝ | 0 < -error-z} = _ at hlow
  change (gaussianReal m v).real {z : ℝ | 0 < error-z} = _ at hhigh
  rw [hlo] at hlow
  rw [hhi] at hhigh
  have hs : Icc (-error) error = Iic error \ Iio (-error) := by
    ext z
    simp only [mem_Icc, Set.mem_sdiff, mem_Iic, mem_Iio, not_lt]
    exact and_comm
  have hsub : Iio (-error) ⊆ Iic error := by
    intro z hz
    change z < -error at hz
    change z ≤ error
    linarith
  have hset : {z | |X z| ≤ error} = X ⁻¹' Icc (-error) error := by
    ext z
    change |X z| ≤ error ↔ -error ≤ X z ∧ X z ≤ error
    exact abs_le
  rw [hset]
  change mu.real {z | -error ≤ X z ∧ X z ≤ error} = _
  rw [hX.measureReal_eq (p := fun x ↦ -error ≤ x ∧ x ≤ error) measurableSet_Icc]
  change (gaussianReal m v).real (Icc (-error) error) = _
  rw [hs,
    measureReal_sdiff hsub measurableSet_Iio,
    ← measureReal_congr Iio_ae_eq_Iic, hhigh, hlow]

/-- A good full-path event and a strict reference margin determine a native
binary mark. Only the Gaussian strip and the proved tube failure are paid. -/
theorem native_gaussian_mark_error {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    {N : ℕ} (X : Ω → ℝ) {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) mu) (hv : v ≠ 0)
    (guard score : Ω → ℝ → Fin N → ℝ) (r H : Ω → ℝ)
    (search : ∀ z, NativeSearch (guard z) (score z) (r z) (H z))
    (good money : Fin N) (A : Set Ω) (tube : Set Ω) (htm : MeasurableSet tube)
    {epsilon error : ℝ} (he : 0 ≤ error) (hmass : 1 - epsilon ≤ mu.real tube)
    (hr : ∀ z ∈ tube, r z ≤ H z)
    (hg : ∀ z ∈ tube, 0 ≤ guard z (r z) good)
    (hm : ∀ z ∈ tube, 0 ≤ guard z (r z) money)
    (others : ∀ z ∈ tube, ∀ j, j ≠ good → j ≠ money → guard z (r z) j < 0)
    (same : ∀ z ∈ tube, z ∈ A ↔ (search z).event = some (r z, good))
    (herr : ∀ z ∈ tube, |score z (r z) good - score z (r z) money - X z| ≤ error) :
    |mu.real A -
      normalCDF (m / Real.sqrt v)| ≤
      min 1 (epsilon + normalCDF ((error-m)/Real.sqrt v) -
        normalCDF ((-error-m)/Real.sqrt v)) := by
  let B : Set Ω := {z | 0 < X z}
  let thin : Set Ω := {z | |X z| ≤ error}
  have hb : mu.real tubeᶜ ≤ epsilon := by
    have h := probReal_add_probReal_compl (μ := mu) htm
    linarith
  have hd : A \ B ⊆ tubeᶜ ∪ thin := by
    rintro z ⟨ha,hb⟩
    by_cases hz : z ∈ tube
    · right
      have hn : X z ≤ 0 := le_of_not_gt hb
      have ha' := (qualified_pair_release (search z) (hr z hz) good money
        (hg z hz) (hm z hz) (others z hz)).mp ((same z hz).mp ha)
      have hbound := (abs_le.mp (herr z hz)).2
      change |X z| ≤ error
      rw [abs_of_nonpos hn]
      rcases ha' with h | h
      · linarith
      · linarith [h.1]
    · exact Or.inl hz
  have hd' : B \ A ⊆ tubeᶜ ∪ thin := by
    rintro z ⟨hb,ha⟩
    by_cases hz : z ∈ tube
    · right
      have hp : 0 < X z := hb
      have ha' := (qualified_pair_release (search z) (hr z hz) good money
        (hg z hz) (hm z hz) (others z hz)).not.mp (fun h ↦ ha ((same z hz).mpr h))
      have hnon : score z (r z) good - score z (r z) money ≤ 0 := by
        by_contra hh
        exact ha' (Or.inl (lt_of_not_ge hh))
      have hbound := (abs_le.mp (herr z hz)).1
      change |X z| ≤ error
      rw [abs_of_pos hp]
      linarith
    · exact Or.inl hz
  have hAB : |mu.real A - mu.real B| ≤ mu.real (tubeᶜ ∪ thin) := by
    have h1 : A ⊆ B ∪ (tubeᶜ ∪ thin) := by
      intro z hz
      by_cases h : z ∈ B
      · exact Or.inl h
      · exact Or.inr (hd ⟨hz,h⟩)
    have h2 : B ⊆ A ∪ (tubeᶜ ∪ thin) := by
      intro z hz
      by_cases h : z ∈ A
      · exact Or.inl h
      · exact Or.inr (hd' ⟨hz,h⟩)
    exact event_probability_error mu A B (tubeᶜ ∪ thin) h1 h2
  have hstrip := gaussian_strip_chance hX hv he
  have hbound := hAB.trans ((measureReal_union_le _ _).trans (add_le_add hb le_rfl))
  have hunit : |mu.real A - mu.real B| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := mu) (s := A),
      measureReal_nonneg (μ := mu) (s := B), measureReal_le_one (μ := mu) (s := A),
      measureReal_le_one (μ := mu) (s := B)]
  rw [← gaussian_positive_chance hX hv]
  exact le_min hunit (by
    change _ ≤ epsilon + _ - _
    change _ ≤ epsilon + mu.real {z | |X z| ≤ error} at hbound
    linarith)

/-- One-sided TX1.11 Gaussian probability enclosures, including ties on the actual read. -/
theorem native_gaussian_chance_bounds {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    {N : ℕ} (X : Ω → ℝ) {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) mu) (hv : v ≠ 0)
    (guard score : Ω → ℝ → Fin N → ℝ) (r H : Ω → ℝ)
    (search : ∀ z, NativeSearch (guard z) (score z) (r z) (H z))
    (good money : Fin N) (A : Set Ω) (tube : Set Ω) (htm : MeasurableSet tube)
    {epsilon error : ℝ} (hmass : 1 - epsilon ≤ mu.real tube)
    (hr : ∀ z ∈ tube, r z ≤ H z)
    (hg : ∀ z ∈ tube, 0 ≤ guard z (r z) good)
    (hm : ∀ z ∈ tube, 0 ≤ guard z (r z) money)
    (others : ∀ z ∈ tube, ∀ j, j ≠ good → j ≠ money → guard z (r z) j < 0)
    (same : ∀ z ∈ tube, z ∈ A ↔ (search z).event = some (r z, good))
    (herr : ∀ z ∈ tube, |score z (r z) good - score z (r z) money - X z| ≤ error) :
    max 0 (normalCDF ((m-error)/Real.sqrt v)-epsilon) ≤ mu.real A ∧
      mu.real A ≤ min 1 (normalCDF ((m+error)/Real.sqrt v)+epsilon) := by
  have hbad : mu.real tubeᶜ ≤ epsilon := by
    have hh := probReal_add_probReal_compl (μ := mu) htm
    linarith
  have hlo : {z | error < X z} ⊆ A ∪ tubeᶜ := by
    intro z hz
    by_cases ht : z ∈ tube
    · left
      apply (same z ht).mpr
      apply (qualified_pair_release (search z) (hr z ht) good money
        (hg z ht) (hm z ht) (others z ht)).mpr
      left
      have hh := (abs_le.mp (herr z ht)).1
      change error < X z at hz
      linarith
    · exact Or.inr ht
  have hhi : A ⊆ {z | -error ≤ X z} ∪ tubeᶜ := by
    intro z hz
    by_cases ht : z ∈ tube
    · left
      have hh := (abs_le.mp (herr z ht)).2
      have hsign := (qualified_pair_release (search z) (hr z ht) good money
        (hg z ht) (hm z ht) (others z ht)).mp ((same z ht).mp hz)
      change -error ≤ X z
      rcases hsign with hs | hs
      · linarith
      · linarith [hs.1]
    · exact Or.inr ht
  have hlow := gaussian_positive_chance (gaussianReal_sub_const hX error) hv
  have hhigh := gaussian_positive_chance (gaussianReal_add_const hX error) hv
  have hslo : {z | 0 < X z-error} = {z | error < X z} := by
    ext z
    change 0 < X z - error ↔ error < X z
    exact sub_pos
  rw [hslo] at hlow
  have hatom : ∀ᵐ z ∂mu, X z ≠ -error := by
    have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
    rw [ae_iff]
    simp only [not_not]
    exact (hX.measure_eq (measurableSet_singleton (-error))).trans (measure_singleton _)
  have hsHi : {z | 0 < X z+error} =ᵐ[mu] {z | -error ≤ X z} := by
    filter_upwards [hatom] with z hz
    apply propext
    constructor
    · intro h; linarith
    · intro h
      have hlt := lt_of_le_of_ne h (Ne.symm hz)
      linarith
  rw [measureReal_congr hsHi] at hhigh
  constructor
  · apply max_le measureReal_nonneg
    have hh := (measureReal_mono (μ := mu) hlo).trans (measureReal_union_le _ _)
    rw [hlow] at hh
    linarith
  · apply le_min measureReal_le_one
    have hh := (measureReal_mono (μ := mu) hhi).trans (measureReal_union_le _ _)
    rw [hhigh] at hh
    linarith

end
end MindFormal.Transactions
