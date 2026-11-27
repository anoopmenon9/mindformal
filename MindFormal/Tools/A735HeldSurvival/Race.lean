import Mathlib
set_option linter.style.header false

/-! G21, the race algebra of independent real passage times: the exact
first-winner mass as a Stieltjes survival product, the deferral product,
null ties for atomless laws, and normalization of the winners and deferral. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype ι] [DecidableEq ι]

/-- The strict first winner `i` by deadline `H`. -/
def firstBy (τ : ι → Ω → ℝ) (i : ι) (H : ℝ) : Set Ω :=
  {ω | τ i ω ≤ H ∧ ∀ j, j ≠ i → τ i ω < τ j ω}

/-- No passage by the deadline. -/
def noneBy (τ : ι → Ω → ℝ) (H : ℝ) : Set Ω := {ω | ∀ j, H < τ j ω}

omit [DecidableEq ι] in
theorem noneBy_mass (τ : ι → Ω → ℝ) (hi : iIndepFun τ μ) (H : ℝ) :
    μ.real (noneBy τ H) = ∏ j, μ.real {ω | H < τ j ω} := by
  have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi) Finset.univ
    (sets := fun _ ↦ Ioi H) (fun _ _ ↦ measurableSet_Ioi)
  have he : noneBy τ H = ⋂ j ∈ (Finset.univ : Finset ι), τ j ⁻¹' Ioi H := by
    ext ω
    simp [noneBy]
  rw [Measure.real, he, h, ENNReal.toReal_prod]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The first-winner mass against any finite set of rivals not containing
the candidate, as the Stieltjes survival product. -/
theorem firstAmong_lintegral (τ : ι → Ω → ℝ) (hm : ∀ j, Measurable (τ j))
    [IsFiniteMeasure μ] (hi : iIndepFun τ μ) (i : ι) (R : Finset ι) (hiR : i ∉ R) (H : ℝ) :
    μ {ω | τ i ω ≤ H ∧ ∀ j ∈ R, τ i ω < τ j ω} =
      ∫⁻ t in Iic H, ∏ j ∈ R, μ {ω | t < τ j ω} ∂(μ.map (τ i)) := by
  classical
  let Y : Ω → R → ℝ := fun ω j ↦ τ j ω
  have hY : Measurable Y := Measurable.of_eval fun j ↦ hm j
  have hind : IndepFun (τ i) Y μ := by
    have h := hi.indepFun_finset {i} R (by simpa using hiR) hm
    exact h.comp (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset ι)))
      measurable_id
  let A : Set (ℝ × (R → ℝ)) := {p | p.1 ≤ H} ∩ ⋂ j : R, {p | p.1 < p.2 j}
  have hA : MeasurableSet A :=
    (measurableSet_le measurable_fst measurable_const).inter (MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd))
  have hset : {ω | τ i ω ≤ H ∧ ∀ j ∈ R, τ i ω < τ j ω} = (fun ω ↦ (τ i ω, Y ω)) ⁻¹' A := by
    ext ω
    simp only [A, Y, mem_preimage, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ h2 j j.property⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, hj⟩⟩⟩
  have hB (t : ℝ) : MeasurableSet (⋂ j : R, {y : R → ℝ | t < y j}) :=
    MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)
  have hsection (t : ℝ) : Prod.mk t ⁻¹' A = if t ≤ H then ⋂ j : R, {y : R → ℝ | t < y j}
      else ∅ := by
    ext y
    by_cases ht : t ≤ H <;> simp [A, ht]
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map (hm i).aemeasurable hY.aemeasurable).mp hind
  rw [hset, ← Measure.map_apply ((hm i).prodMk hY) hA, hlaw, Measure.prod_apply hA,
    ← lintegral_indicator measurableSet_Iic]
  apply lintegral_congr
  intro t
  rw [hsection]
  by_cases ht : t ≤ H
  · rw [ite_eq_left ht, indicator_of_mem (show t ∈ Iic H from ht), Measure.map_apply hY (hB t)]
    have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi) R
      (sets := fun _ ↦ Ioi t) (fun _ _ ↦ measurableSet_Ioi)
    have he : Y ⁻¹' (⋂ j : R, {y : R → ℝ | t < y j}) = ⋂ j ∈ R, τ j ⁻¹' Ioi t := by
      ext ω
      simp only [mem_preimage, mem_iInter, mem_ofPred_eq, mem_Ioi, Y]
      exact ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h j j.property⟩
    rw [he, h]
    rfl
  · rw [ite_eq_right ht, measure_empty, indicator_of_notMem (show t ∉ Iic H from ht)]

omit [Fintype ι] [DecidableEq ι] in
/-- The first-winner mass against a finite rival set, as a real integral. -/
theorem firstAmong_mass (τ : ι → Ω → ℝ) (hm : ∀ j, Measurable (τ j)) [IsFiniteMeasure μ]
    (hi : iIndepFun τ μ) (i : ι) (R : Finset ι) (hiR : i ∉ R) (H : ℝ) :
    μ.real {ω | τ i ω ≤ H ∧ ∀ j ∈ R, τ i ω < τ j ω} =
      ∫ t in Iic H, ∏ j ∈ R, μ.real {ω | t < τ j ω} ∂(μ.map (τ i)) := by
  rw [Measure.real, firstAmong_lintegral τ hm hi i R hiR H, ← integral_toReal]
  · congr 1
    funext t
    rw [ENNReal.toReal_prod]
    rfl
  · refine Measurable.aemeasurable (Finset.measurable_prod _ fun j _ ↦ ?_)
    apply Antitone.measurable
    intro s t hst
    exact measure_mono fun ω (hω : t < τ j ω) ↦ lt_of_le_of_lt hst hω
  · exact Eventually.of_forall fun t ↦ ENNReal.prod_lt_top fun j _ ↦ measure_lt_top _ _

omit [Fintype ι] [DecidableEq ι] in
/-- The deferral mass over a finite option set. -/
theorem noneAmong_mass (τ : ι → Ω → ℝ) (hi : iIndepFun τ μ) (R : Finset ι) (H : ℝ) :
    μ.real {ω | ∀ j ∈ R, H < τ j ω} = ∏ j ∈ R, μ.real {ω | H < τ j ω} := by
  have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi) R
    (sets := fun _ ↦ Ioi H) (fun _ _ ↦ measurableSet_Ioi)
  have he : {ω | ∀ j ∈ R, H < τ j ω} = ⋂ j ∈ R, τ j ⁻¹' Ioi H := by
    ext ω
    simp
  rw [Measure.real, he, h, ENNReal.toReal_prod]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Independent times with an atomless law for one of them do not tie. -/
theorem tie_null (τ : ι → Ω → ℝ) (hm : ∀ j, Measurable (τ j)) [IsFiniteMeasure μ]
    (hi : iIndepFun τ μ) {i j : ι} (hij : i ≠ j)
    (hatom : ∀ t, μ {ω | τ j ω = t} = 0) : μ {ω | τ i ω = τ j ω} = 0 := by
  have hind := hi.indepFun hij
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map (hm i).aemeasurable
    (hm j).aemeasurable).mp hind
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
  have he : {ω | τ i ω = τ j ω} = (fun ω ↦ (τ i ω, τ j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [he, ← Measure.map_apply ((hm i).prodMk (hm j)) hD, hlaw, Measure.prod_apply hD]
  refine (lintegral_congr fun t ↦ ?_).trans lintegral_zero
  change (μ.map (τ j)) {y | t = y} = 0
  have hs : {y : ℝ | t = y} = {t} := by ext y; simp [eq_comm]
  rw [hs, Measure.map_apply (hm j) (measurableSet_singleton t)]
  have : τ j ⁻¹' {t} = {ω | τ j ω = t} := rfl
  rw [this, hatom t]

omit [Fintype ι] [DecidableEq ι] in
theorem firstBy_measurable [Countable ι] (τ : ι → Ω → ℝ) (hm : ∀ j, Measurable (τ j))
    (i : ι) (H : ℝ) : MeasurableSet (firstBy τ i H) := by
  have he : firstBy τ i H = {ω | τ i ω ≤ H} ∩ ⋂ j, ⋂ (_ : j ≠ i), {ω | τ i ω < τ j ω} := by
    ext ω
    simp only [firstBy, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [he]
  exact (measurableSet_le (hm i) measurable_const).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hm i) (hm j))

omit [Fintype ι] [DecidableEq ι] in
theorem noneBy_measurable [Countable ι] (τ : ι → Ω → ℝ) (hm : ∀ j, Measurable (τ j)) (H : ℝ) :
    MeasurableSet (noneBy τ H) := by
  have he : noneBy τ H = ⋂ j, {ω | H < τ j ω} := by ext ω; simp [noneBy]
  rw [he]
  exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (hm j)

omit [DecidableEq ι] in
/-- With null ties, the strict winners and the deferral exhaust the mass:
`∑_i G_i + G_⊥ = 1`. -/
theorem race_normalization [Nonempty ι] (τ : ι → Ω → ℝ) (hm : ∀ j, Measurable (τ j))
    [IsProbabilityMeasure μ] (hties : ∀ i j, i ≠ j → μ {ω | τ i ω = τ j ω} = 0) (H : ℝ) :
    (∑ i, μ.real (firstBy τ i H)) + μ.real (noneBy τ H) = 1 := by
  have hnt : ∀ᵐ ω ∂μ, ∀ i j, i ≠ j → τ i ω ≠ τ j ω := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    · have h := hties i j hij
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with ω hω _
      exact hω
  have hpt : ∀ᵐ ω ∂μ, (∑ i, (firstBy τ i H).indicator (fun _ ↦ (1 : ℝ)) ω) +
      (noneBy τ H).indicator (fun _ ↦ (1 : ℝ)) ω = 1 := by
    filter_upwards [hnt] with ω hω
    obtain ⟨i0, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun j ↦ τ j ω)
      Finset.univ_nonempty
    by_cases hH : τ i0 ω ≤ H
    · have hin : ω ∈ firstBy τ i0 H :=
        ⟨hH, fun j hj ↦ lt_of_le_of_ne (hmin j (Finset.mem_univ j)) (hω i0 j (Ne.symm hj))⟩
      have hout : ω ∉ noneBy τ H := fun h ↦ (not_lt_of_ge hH) (h i0)
      rw [Finset.sum_eq_single i0, indicator_of_mem hin, indicator_of_notMem hout, add_zero]
      · intro k _ hk
        apply indicator_of_notMem
        rintro ⟨_, hk2⟩
        exact (not_lt_of_ge (hmin k (Finset.mem_univ k))) (hk2 i0 (Ne.symm hk))
      · intro h
        exact absurd (Finset.mem_univ i0) h
    · have hin : ω ∈ noneBy τ H := fun j ↦
        lt_of_lt_of_le (lt_of_not_ge hH) (hmin j (Finset.mem_univ j))
      rw [Finset.sum_eq_zero, indicator_of_mem hin, zero_add]
      intro k _
      apply indicator_of_notMem
      rintro ⟨hk1, _⟩
      exact hH ((hmin k (Finset.mem_univ k)).trans hk1)
  have hint := integral_congr_ae hpt
  rw [integral_add (integrable_finsetSum _ fun i _ ↦
      (integrable_const (1 : ℝ)).indicator (firstBy_measurable τ hm i H))
    ((integrable_const (1 : ℝ)).indicator (noneBy_measurable τ hm H)),
    integral_finsetSum _ fun i _ ↦
      (integrable_const (1 : ℝ)).indicator (firstBy_measurable τ hm i H)] at hint
  simp only [integral_indicator_const _ (firstBy_measurable τ hm _ H),
    integral_indicator_const _ (noneBy_measurable τ hm H), smul_eq_mul, mul_one,
    integral_const, probReal_univ] at hint
  exact hint

end
end MindFormal.A735HeldSurvival
