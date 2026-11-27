import MindFormal.Tools.A735HeldSurvival.Race
set_option linter.style.header false

/-! G21, the density of an absolutely continuous nonnegative time: its
Radon–Nikodym density `f`, the survival identity `S(t) = 1 - ∫₀ᵗ f`, the
derivative `S' = -f` almost everywhere on `(0, ∞)`, and the race masses as
displayed integrals `∫₀ᴴ fᵢ ∏ Sⱼ dt`. Pure measure theory. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The density `f` of the law of `Y`. -/
def lawDensity (μ : Measure Ω) (Y : Ω → ℝ) (t : ℝ) : ℝ :=
  ((μ.map Y).rnDeriv volume t).toReal

omit [IsProbabilityMeasure μ] in
theorem lawDensity_nonneg (Y : Ω → ℝ) (t : ℝ) : 0 ≤ lawDensity μ Y t := ENNReal.toReal_nonneg

omit [IsProbabilityMeasure μ] in
theorem lawDensity_measurable (Y : Ω → ℝ) : Measurable (lawDensity μ Y) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem lawDensity_spec {Y : Ω → ℝ} (hac : μ.map Y ≪ volume) :
    μ.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (lawDensity μ Y t)) := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top (μ.map Y) volume] with t ht
  rw [lawDensity, ENNReal.ofReal_toReal ht.ne]

theorem lawDensity_integrable (Y : Ω → ℝ) :
    Integrable (lawDensity μ Y) volume := by
  exact integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top _ _).ne

theorem law_set_eq {Y : Ω → ℝ} (hY : Measurable Y) (hac : μ.map Y ≪ volume) {s : Set ℝ}
    (hs : MeasurableSet s) :
    μ.real (Y ⁻¹' s) = ∫ t in s, lawDensity μ Y t := by
  have h := congrArg (fun ρ : Measure ℝ ↦ ρ s) (lawDensity_spec hac)
  rw [Measure.map_apply hY hs, withDensity_apply _ hs] at h
  rw [Measure.real, h, ← ofReal_integral_eq_lintegral_ofReal
    (lawDensity_integrable (μ := μ) Y).integrableOn
    (Eventually.of_forall fun t ↦ lawDensity_nonneg Y t), ENNReal.toReal_ofReal
    (setIntegral_nonneg hs fun t _ ↦ lawDensity_nonneg Y t)]

/-- RT1.6: the survival function of a nonnegative time with a density is
`S(t) = 1 - ∫₀ᵗ f`. -/
theorem survival_eq_density {Y : Ω → ℝ} (hY : Measurable Y) (hac : μ.map Y ≪ volume)
    (hpos : ∀ ω, 0 ≤ Y ω) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < Y ω} = 1 - ∫ s in (0 : ℝ)..t, lawDensity μ Y s := by
  have h0 : μ (Y ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply hY (measurableSet_singleton 0)]
    exact hac (Real.volume_singleton)
  have hle : {ω | Y ω ≤ t} =ᵐ[μ] Y ⁻¹' Ioc 0 t := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with ω hω
    apply propext
    simp only [mem_preimage, mem_singleton_iff] at hω
    exact ⟨fun h ↦ ⟨lt_of_le_of_ne (hpos ω) (Ne.symm hω), h⟩, fun h ↦ h.2⟩
  have hc : {ω | t < Y ω} = {ω | Y ω ≤ t}ᶜ := by ext ω; simp
  rw [hc, measureReal_compl (measurableSet_le hY measurable_const), probReal_univ,
    measureReal_congr hle, law_set_eq hY hac measurableSet_Ioc,
    intervalIntegral.integral_of_le ht]

/-- RT1.6: `f = -S'` almost everywhere on `(0, ∞)`. -/
theorem survival_hasDerivAt {Y : Ω → ℝ} (hY : Measurable Y) (hac : μ.map Y ≪ volume)
    (hpos : ∀ ω, 0 ≤ Y ω) :
    ∀ᵐ t, 0 < t → HasDerivAt (fun u ↦ μ.real {ω | u < Y ω}) (-lawDensity μ Y t) t := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    (lawDensity_integrable (μ := μ) Y).locallyIntegrable] with t ht htp
  have hd := (ht 0).const_sub 1
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds htp] with u hu
  exact survival_eq_density hY hac hpos hu.le

theorem density_zero_neg {Y : Ω → ℝ} (hY : Measurable Y) (hac : μ.map Y ≪ volume)
    (hpos : ∀ ω, 0 ≤ Y ω) : ∀ᵐ t ∂volume.restrict (Iio 0), lawDensity μ Y t = 0 := by
  have h : ∫ t in Iio 0, lawDensity μ Y t = 0 := by
    rw [← law_set_eq hY hac measurableSet_Iio]
    have : Y ⁻¹' Iio 0 = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact hpos ω
    simp [this]
  exact (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t ↦ lawDensity_nonneg Y t)
    (lawDensity_integrable (μ := μ) Y).integrableOn).mp h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- RT1.6's displayed first-winner probability against a finite rival set:
`P(i first by H) = ∫₀ᴴ fᵢ(t) ∏_{j ∈ R} Sⱼ(t) dt`. -/
theorem firstAmong_density (τ : ι → Ω → ℝ) (hm : ∀ j, Measurable (τ j)) (hi : iIndepFun τ μ)
    (hac : ∀ j, μ.map (τ j) ≪ volume) (hpos : ∀ j ω, 0 ≤ τ j ω) (i : ι) (R : Finset ι)
    (hiR : i ∉ R) {H : ℝ} (hH : 0 ≤ H) :
    μ.real {ω | τ i ω ≤ H ∧ ∀ j ∈ R, τ i ω < τ j ω} = ∫ t in (0 : ℝ)..H,
      lawDensity μ (τ i) t * ∏ j ∈ R, μ.real {ω | t < τ j ω} := by
  let f := lawDensity μ (τ i)
  let φ : ℝ → ℝ := fun t ↦ ∏ j ∈ R, μ.real {ω | t < τ j ω}
  have hφm : Measurable φ := Finset.measurable_prod _ fun j _ ↦ by
    apply Antitone.measurable
    intro s t hst
    exact measureReal_mono fun ω (hω : t < τ j ω) ↦ lt_of_le_of_lt hst hω
  have hφb (t : ℝ) : |φ t| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ measureReal_nonneg)]
    exact Finset.prod_le_one₀ (fun j _ ↦ measureReal_nonneg) fun j _ ↦ measureReal_le_one
  rw [firstAmong_mass τ hm hi i R hiR H, lawDensity_spec (hac i)]
  have he : (fun t ↦ ENNReal.ofReal (f t)) = fun t ↦ ((f t).toNNReal : ℝ≥0∞) := rfl
  change ∫ t in Iic H, φ t ∂volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) = _
  rw [he, setIntegral_withDensity_eq_setIntegral_smul₀
    ((lawDensity_measurable (τ i)).real_toNNReal.aemeasurable) _ measurableSet_Iic]
  have hsmul : (fun t ↦ (f t).toNNReal • φ t) = fun t ↦ f t * φ t := by
    funext t
    rw [NNReal.smul_def, Real.coe_toNNReal _ (lawDensity_nonneg _ t), smul_eq_mul]
  rw [hsmul]
  have hint : IntegrableOn (fun t ↦ f t * φ t) (Iic H) volume :=
    ((lawDensity_integrable (μ := μ) (τ i)).mul_of_top_left
      (memLp_top_of_bound hφm.aestronglyMeasurable 1
        (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hφb t))).integrableOn
  have hsplit : Iic H = Iio 0 ∪ Icc 0 H := by
    ext t
    simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
    constructor
    · intro h
      by_cases h0 : t < 0
      · exact Or.inl h0
      · exact Or.inr ⟨le_of_not_gt h0, h⟩
    · rintro (h | h)
      · linarith
      · exact h.2
  have hdisj : Disjoint (Iio (0 : ℝ)) (Icc 0 H) :=
    disjoint_left.mpr fun t h1 h2 ↦ (not_lt_of_ge h2.1) h1
  have h1 : IntegrableOn (fun t ↦ f t * φ t) (Iio 0) volume :=
    hint.mono_set (by rw [hsplit]; exact subset_union_left)
  have h2 : IntegrableOn (fun t ↦ f t * φ t) (Icc 0 H) volume :=
    hint.mono_set (by rw [hsplit]; exact subset_union_right)
  rw [hsplit, setIntegral_union (s := Iio 0) (t := Icc 0 H) hdisj measurableSet_Icc h1 h2]
  have hz : ∫ t in Iio 0, f t * φ t = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [density_zero_neg (hm i) (hac i) (hpos i)] with t ht
    simp only [f, Pi.zero_apply] at ht ⊢
    rw [ht, zero_mul]
  rw [hz, zero_add, intervalIntegral.integral_of_le hH, integral_Icc_eq_integral_Ioc]

/-- RT1.6's displayed first-winner probability: for independent nonnegative
times with densities, `P(i first by H) = ∫₀ᴴ fᵢ(t) ∏_{j≠i} Sⱼ(t) dt`. -/
theorem firstBy_density (τ : ι → Ω → ℝ) (hm : ∀ j, Measurable (τ j)) (hi : iIndepFun τ μ)
    (hac : ∀ j, μ.map (τ j) ≪ volume) (hpos : ∀ j ω, 0 ≤ τ j ω) (i : ι) {H : ℝ}
    (hH : 0 ≤ H) :
    μ.real (firstBy τ i H) = ∫ t in (0 : ℝ)..H, lawDensity μ (τ i) t *
      ∏ j ∈ Finset.univ.erase i, μ.real {ω | t < τ j ω} := by
  rw [← firstAmong_density τ hm hi hac hpos i _ (Finset.notMem_erase i _) hH]
  congr 1
  ext ω
  simp only [firstBy, mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true]

end
end MindFormal.A735HeldSurvival
