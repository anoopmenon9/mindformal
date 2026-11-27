import MindFormal.Tools.CompanionObservation.Testing
import MindFormal.Tools.FiniteVariationQuadraticVariation
import MindFormal.Tools.GroupsWorld.WeightedSemimartingale

set_option linter.style.header false

namespace MindFormal.CompanionObservation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology BrownianFiltration
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Original finite-source additive rows retain their cross-loading
after arbitrary continuous finite-variation writer terms are added. -/
theorem additive_covariation (hB : BrownianFiltration μ ℱ B)
    (a b : J → ℝ) (A C : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hA : ∀ t, Measurable (A t)) (hC : ∀ t, Measurable (C t))
    (hAc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ A t ω) (Icc 0 T))
    (hAv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ A t ω) (Icc 0 T))
    (hCc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ C t ω) (Icc 0 T))
    (hCv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ C t ω) (Icc 0 T)) :
    TendstoInMeasure μ (covariationSum (loadedSum a B + A) (loadedSum b B + C) T)
      atTop (fun _ ↦ (∑ j, a j * b j) * T) := by
  have hsum : loadedSum (a + b) B = loadedSum a B + loadedSum b B := by
    funext t ω
    simp [loadedSum, add_mul, Finset.sum_add_distrib]
  have hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ (A + C) t ω) (Icc 0 T) := by
    filter_upwards [hAc, hCc] with ω ha hb
    exact ha.add hb
  have hv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ (A + C) t ω) (Icc 0 T) := by
    filter_upwards [hAv, hCv] with ω ha hb
    exact GroupsWorld.boundedVariationOn_add_real ha hb
  have hq (d : J → ℝ) := hB.tendstoInMeasure_loaded_qv d T
  have h := (((tendstoInMeasure_qv_add_bv (loadedSum (a + b) B) (A + C) T
    (hB.measurable_loadedSum _) (fun t ↦ (hA t).add (hC t)) hc hv (hq _)).sub_real_noMeas
      (tendstoInMeasure_qv_add_bv (loadedSum a B) A T
        (hB.measurable_loadedSum _) hA hAc hAv (hq _))).sub_real_noMeas
      (tendstoInMeasure_qv_add_bv (loadedSum b B) C T
        (hB.measurable_loadedSum _) hC hCc hCv (hq _))).const_mul_real_noMeas (1 / 2 : ℝ)
  have hn : loadNormSq (a + b) - loadNormSq a - loadNormSq b = 2 * ∑ j, a j * b j := by
    simp only [loadNormSq, ← Finset.sum_sub_distrib, Finset.mul_sum, Pi.add_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  apply h.congr
  · intro n
    filter_upwards with ω
    rw [covariationSum_polarization]
    have he : loadedSum (a + b) B + (A + C) =
        (loadedSum a B + A) + (loadedSum b B + C) := by
      rw [hsum]
      abel
    rw [he]
    ring
  · filter_upwards with ω
    nlinarith [hn]

abbrev PairedPath := (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)

/-- Finite observations of complete coordinate paths, using fixed uniform
partitions. The limiting separator below is measurable in precisely these reads. -/
def pathCovariation (T : ℝ≥0) (n : ℕ) (p : PairedPath) : ℝ :=
  covariationSum (fun t p ↦ p.1 t) (fun t p ↦ p.2 t) T n p

theorem measurable_pathCovariation (T : ℝ≥0) (n : ℕ) :
    Measurable (pathCovariation T n) := by
  unfold pathCovariation covariationSum
  fun_prop

theorem recordTV_le_one {R : Type*} [MeasurableSpace R] (μ ν : Measure R)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : recordTV μ ν ≤ 1 := by
  apply csSup_le (show (tvTests μ ν).Nonempty from
    ⟨0, 0, measurable_const, fun _ ↦ by simp, by simp⟩)
  rintro r ⟨f, hf, hb, rfl⟩
  have hi (η : Measure R) [IsProbabilityMeasure η] : (∫ x, f x ∂η) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg (fun x ↦ (hb x).1), ?_⟩
    simpa using integral_mono (test_integrable η hf hb) (integrable_const (1 : ℝ))
      (fun x ↦ (hb x).2)
  exact abs_le.mpr ⟨by linarith [(hi μ).1, (hi ν).2],
    by linarith [(hi μ).2, (hi ν).1]⟩

theorem recordTV_self {R : Type*} [MeasurableSpace R] (μ : Measure R) :
    recordTV μ μ = 0 := by
  have he : tvTests μ μ = {0} := by
    ext r
    constructor
    · rintro ⟨f, _, _, rfl⟩
      simp
    · rintro rfl
      exact ⟨0, measurable_const, fun _ ↦ by simp, by simp⟩
  simp [recordTV, he]

/-- A fixed deterministic subsequence gives a measurable limit event of
probability one and zero under the two laws. No abstract bracket measurability
or uncountable pathwise null-set intersection is used. -/
theorem distinct_statistic_limits {R : Type*} [MeasurableSpace R]
    (μ ν : Measure R) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (q : ℕ → R → ℝ) (hq : ∀ n, Measurable (q n)) (a b : ℝ) (hab : a ≠ b)
    (ha : TendstoInMeasure μ q atTop (fun _ ↦ a))
    (hb : TendstoInMeasure ν q atTop (fun _ ↦ b)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      MeasurableSet {p | Tendsto (fun n ↦ q (ns n) p) atTop (𝓝 a)} ∧
      μ {p | Tendsto (fun n ↦ q (ns n) p) atTop (𝓝 a)} = 1 ∧
      ν {p | Tendsto (fun n ↦ q (ns n) p) atTop (𝓝 a)} = 0 ∧ recordTV μ ν = 1 := by
  obtain ⟨ks, hks, hka⟩ := ha.exists_seq_tendsto_ae
  obtain ⟨ls, hls, hlb⟩ := (hb.comp hks.tendsto_atTop).exists_seq_tendsto_ae
  let ns := ks ∘ ls
  let S := {p | Tendsto (fun n ↦ q (ns n) p) atTop (𝓝 a)}
  have hs : MeasurableSet S := measurableSet_tendsto (𝓝 a) (fun n ↦ hq (ns n))
  have hμ : μ S = 1 := by
    rw [← measure_univ (μ := μ)]
    apply measure_congr
    filter_upwards [hka] with p hp
    apply propext
    constructor
    · intro _
      trivial
    · intro _
      exact hp.comp hls.tendsto_atTop
  have hν : ν S = 0 := by
    have hn : ∀ᵐ p ∂ν, p ∉ S := by
      filter_upwards [hlb] with p hp hpa
      exact hab (tendsto_nhds_unique hpa hp)
    simpa using ae_iff.mp hn
  have hbnd : ∀ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∈ Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ S <;> simp [hx]
  have htest := tv_test_bound μ ν (measurable_const.indicator hs) hbnd
  have hint (η : Measure R) : (∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂η) = η.real S := by
    rw [integral_indicator hs]
    simp
  rw [hint, hint] at htest
  have ht : recordTV μ ν = 1 := by
    apply le_antisymm (recordTV_le_one μ ν)
    simpa [Measure.real, hμ, hν] using htest
  exact ⟨ns, hks.comp hls, hs, hμ, hν, ht⟩

theorem tendstoInMeasure_map_stat {R : Type*} [MeasurableSpace R]
    (μ : Measure Ω) (read : Ω → R) (hr : Measurable read)
    (q : ℕ → R → ℝ) (hq : ∀ n, Measurable (q n)) (a : ℝ)
    (h : TendstoInMeasure μ (fun n ω ↦ q n (read ω)) atTop (fun _ ↦ a)) :
    TendstoInMeasure (μ.map read) q atTop (fun _ ↦ a) := by
  intro ε hε
  have hm (n : ℕ) : MeasurableSet {p | ε ≤ edist (q n p) a} :=
    measurableSet_le measurable_const ((hq n).edist measurable_const)
  simpa only [Measure.map_apply hr (hm _), preimage_ofPred_eq] using h ε hε

end
end MindFormal.CompanionObservation
