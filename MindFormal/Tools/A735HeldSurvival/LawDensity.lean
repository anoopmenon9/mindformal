import Mathlib
set_option linter.style.header false

/-! G21, densities from distribution functions. A real random time whose
distribution function is differentiable with a continuous derivative on
every compact subinterval of `(0, ∞)`, and which is positive almost surely,
has an absolutely continuous law. Pure measure theory. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

theorem deriv_nonneg_of_monotoneOn {F : ℝ → ℝ} {s : Set ℝ} {t d : ℝ}
    (hF : MonotoneOn F s) (hs : s ∈ 𝓝 t) (hd : HasDerivAt F d t) : 0 ≤ d := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with y hy hne
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hne with h | h
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hF hy ht h.le)) (sub_nonpos.mpr h.le)
  · exact div_nonneg (sub_nonneg.mpr (hF ht hy h.le)) (sub_nonneg.mpr h.le)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- On `(ε, b]` the law of `Y` is `F' dt` when `F` is its distribution
function there, differentiable with continuous derivative `F'`. -/
theorem law_restrict_density {Y : Ω → ℝ} (hY : Measurable Y) {F F' : ℝ → ℝ} {ε b : ℝ}
    (hεb : ε < b) (hF : ∀ s ∈ Icc ε b, μ.real {ω | Y ω ≤ s} = F s)
    (hd : ∀ t ∈ Icc ε b, HasDerivAt F (F' t) t) (hc : ContinuousOn F' (Icc ε b)) :
    (μ.map Y).restrict (Ioc ε b) =
      (volume.withDensity (fun t ↦ ENNReal.ofReal (F' t))).restrict (Ioc ε b) := by
  have hmono : MonotoneOn F (Icc ε b) := by
    intro x hx y hy hxy
    rw [← hF x hx, ← hF y hy]
    exact measureReal_mono (fun ω (h : Y ω ≤ x) ↦ h.trans hxy)
  have hpos : ∀ t ∈ Ioo ε b, 0 ≤ F' t := fun t ht ↦
    deriv_nonneg_of_monotoneOn hmono (Icc_mem_nhds ht.1 ht.2) (hd t (Ioo_subset_Icc_self ht))
  have : IsFiniteMeasure ((μ.map Y).restrict (Ioc ε b)) := by infer_instance
  apply Measure.ext_of_Iic
  intro s
  rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    Measure.map_apply hY (measurableSet_Iic.inter measurableSet_Ioc),
    withDensity_apply _ (measurableSet_Iic.inter measurableSet_Ioc)]
  by_cases hs : s ≤ ε
  · have he : Iic s ∩ Ioc ε b = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      linarith
    simp [he]
  · let m := min s b
    have hm : ε ≤ m := le_min (le_of_not_ge hs) hεb.le
    have hmb : m ≤ b := min_le_right _ _
    have he : Iic s ∩ Ioc ε b = Ioc ε m := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, m, le_min_iff]
      tauto
    rw [he]
    have hdiff : Y ⁻¹' Ioc ε m = {ω | Y ω ≤ m} \ {ω | Y ω ≤ ε} := by
      ext ω
      simp only [mem_preimage, mem_Ioc, Set.mem_sdiff, mem_ofPred_eq, not_le]
      tauto
    have hsub : {ω | Y ω ≤ ε} ⊆ {ω | Y ω ≤ m} := fun ω (h : Y ω ≤ ε) ↦ h.trans hm
    have hl : μ (Y ⁻¹' Ioc ε m) = ENNReal.ofReal (F m - F ε) := by
      rw [hdiff, measure_sdiff hsub (measurableSet_le hY measurable_const).nullMeasurableSet
        (measure_ne_top _ _), ← hF m ⟨hm, hmb⟩, ← hF ε ⟨le_rfl, hεb.le⟩]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | Y ω ≤ m}),
        ← ENNReal.ofReal_toReal (measure_ne_top μ {ω | Y ω ≤ ε}),
        ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
      rfl
    have hint : IntervalIntegrable F' volume ε m :=
      (hc.mono (Icc_subset_Icc le_rfl hmb)).intervalIntegrable_of_Icc hm
    have hftc : ∫ t in ε..m, F' t = F m - F ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hd t (by
          rw [uIcc_of_le hm] at ht
          exact ⟨ht.1, ht.2.trans hmb⟩)) hint
    rw [hl, ← hftc, intervalIntegral.integral_of_le hm, ofReal_integral_eq_lintegral_ofReal]
    · exact hint.1
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      have hnull : ∀ᵐ t ∂volume, t ≠ m := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hnull] with t htm ht
      exact hpos t ⟨ht.1, lt_of_le_of_ne (ht.2.trans hmb) (by
        intro h
        apply htm
        exact le_antisymm ht.2 (h ▸ hmb))⟩

omit [IsProbabilityMeasure μ] in
/-- A positive random time whose law is `F' dt` on every `(ε, b]` with
`0 < ε < b` has an absolutely continuous law. -/
theorem law_ac_of_local {Y : Ω → ℝ} (hY : Measurable Y) (hpos : μ {ω | Y ω ≤ 0} = 0)
    (hloc : ∀ ε b, 0 < ε → ε < b → ∃ g : ℝ → ℝ≥0∞,
      (μ.map Y).restrict (Ioc ε b) = (volume.withDensity g).restrict (Ioc ε b)) :
    μ.map Y ≪ volume := by
  intro N hN
  have hcover : N ⊆ Iic 0 ∪ ⋃ n : ℕ, (N ∩ Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)) := by
    intro t ht
    by_cases h0 : t ≤ 0
    · exact Or.inl h0
    · right
      have htp : 0 < t := lt_of_not_ge h0
      obtain ⟨n, hn⟩ := exists_nat_gt (max t (1 / t))
      refine mem_iUnion.mpr ⟨n, ht, ?_, ?_⟩
      · rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 / t < n := (le_max_right _ _).trans_lt hn
        rw [div_lt_iff₀ htp] at h1
        nlinarith
      · have : t < n := (le_max_left _ _).trans_lt hn
        linarith
  have hρ0 : (μ.map Y) (Iic 0) = 0 := by
    rw [Measure.map_apply hY measurableSet_Iic]
    exact hpos
  have hρn (n : ℕ) : (μ.map Y) (N ∩ Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)) = 0 := by
    have hεb : 1 / ((n : ℝ) + 2) < (n : ℝ) + 2 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      linarith
    obtain ⟨g, hg⟩ := hloc _ _ (by positivity) hεb
    have h1 : (μ.map Y).restrict (Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)) N = 0 := by
      rw [hg]
      exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
        (withDensity_absolutelyContinuous _ _) hN
    rwa [Measure.restrict_apply' measurableSet_Ioc] at h1
  exact measure_mono_null hcover (measure_union_null hρ0 (measure_iUnion_null hρn))

end
end MindFormal.A735HeldSurvival
