import MindFormal.Tools.A761WidthSharpness.Sources
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Two events of vanishing probability for one source's continuous path on a compact
horizon: exceeding a large bound anywhere, and leaving a fixed band during a short first
interval (the path starts at zero almost surely). -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open MindFormal.DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- A source's compact path is bounded by `K` except on an event of probability at most `η`. -/
theorem source_bounded (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (j : J) {η : ℝ}
    (hη : 0 < η) : ∃ K : ℝ, 0 < K ∧ μ.real {ω | K < ‖sourcePaths hB H ω j‖} ≤ η := by
  set S : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ) < ‖sourcePaths hB H ω j‖}
  have hm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_lt measurable_const (sourcePath_measurable hB H j).norm
  have hanti : Antitone S := by
    intro k l hkl ω hω
    simp only [S, mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt (by exact_mod_cast hkl) hω
  have hI : (⋂ n, S n) = ∅ := by
    ext ω
    simp only [S, mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖sourcePaths hB H ω j‖
    exact ⟨n, hn⟩
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hI, measure_empty] at h
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr) η hη
  have h1 := hN N le_rfl
  simp only [Function.comp_apply, ENNReal.toReal_zero, Real.dist_eq, sub_zero] at h1
  refine ⟨(N : ℝ) + 1, by positivity, ?_⟩
  refine (measureReal_mono (fun ω hω ↦ ?_)).trans
    ((le_abs_self _).trans h1.le)
  simp only [S, mem_ofPred_eq] at hω ⊢
  linarith

/-- A source's path stays within `r > 0` of zero through a short first interval, except on
an event of probability at most `η`. -/
theorem source_start (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (hH : 0 < H) (j : J) {r η : ℝ}
    (hr : 0 < r) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ H ∧ ∀ d : ℝ≥0, d ≤ δ →
      μ.real {ω | ∃ s : Icc (0 : ℝ≥0) H, (s : ℝ≥0) ≤ d ∧
        r < |sourcePaths hB H ω j s|} ≤ η := by
  set bad : ℝ≥0 → Set Ω := fun d ↦ {ω | ∃ s : Icc (0 : ℝ≥0) H, (s : ℝ≥0) ≤ d ∧
    r < |sourcePaths hB H ω j s|}
  have hclosed (d : ℝ≥0) : IsClosed {w : C(Icc (0 : ℝ≥0) H, ℝ) |
      ∀ s : Icc (0 : ℝ≥0) H, (s : ℝ≥0) ≤ d → |w s| ≤ r} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_abs.comp (continuous_eval_const s)) continuous_const
  have hm (d : ℝ≥0) : MeasurableSet (bad d) := by
    have h := (hclosed d).measurableSet.preimage (sourcePath_measurable hB H j)
    have he : bad d = ((fun ω ↦ sourcePaths hB H ω j) ⁻¹'
        {w : C(Icc (0 : ℝ≥0) H, ℝ) | ∀ s : Icc (0 : ℝ≥0) H, (s : ℝ≥0) ≤ d → |w s| ≤ r})ᶜ := by
      ext ω
      simp only [bad, mem_ofPred_eq, mem_compl_iff, mem_preimage, not_forall, not_le,
        exists_prop]
    rw [he]
    exact h.compl
  have hmono : Monotone bad := by
    intro d d' hdd ω ⟨s, hs, h⟩
    exact ⟨s, hs.trans hdd, h⟩
  set D : ℕ → ℝ≥0 := fun n ↦ min H (1 / ((n : ℝ≥0) + 1))
  have hDanti : Antitone fun n ↦ bad (D n) := by
    intro k l hkl
    apply hmono
    apply min_le_min le_rfl
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (by exact_mod_cast hkl) 1
  have hstart : ∀ᵐ ω ∂μ, sourcePaths hB H ω j ⟨0, le_rfl, bot_le⟩ = 0 := by
    filter_upwards [(hB.brownian j).mk_ae_forall_eq, (hB.brownian j).eval_zero_ae_eq_zero]
      with ω h1 h2
    rw [sourcePaths_apply]
    change (hB.brownian j).toIsPreBrownianReal.mk (B j) 0 ω = 0
    rw [h1 0, h2]
  have hI : (⋂ n, bad (D n)) ⊆ {ω | r ≤ |sourcePaths hB H ω j ⟨0, le_rfl, bot_le⟩|} := by
    intro ω hω
    simp only [mem_iInter] at hω
    simp only [mem_ofPred_eq]
    by_contra hlt
    push Not at hlt
    have hc : ContinuousAt (fun s ↦ |sourcePaths hB H ω j s|) ⟨0, le_rfl, bot_le⟩ :=
      (continuous_abs.comp (sourcePaths hB H ω j).continuous).continuousAt
    obtain ⟨U, hU, hUsub⟩ := Metric.mem_nhds_iff.mp
      (hc.preimage_mem_nhds (Iio_mem_nhds hlt))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hU
    obtain ⟨s, hs, hrs⟩ := hω n
    have hsd : (s : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
      have := hs.trans (min_le_right _ _)
      exact_mod_cast this
    have hsU : s ∈ Metric.ball (⟨0, le_rfl, bot_le⟩ : Icc (0 : ℝ≥0) H) U := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      change dist (s : ℝ≥0) 0 < U
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.1.coe_nonneg]
      linarith
    have := hUsub hsU
    simp only [mem_preimage, mem_Iio] at this
    linarith
  have hnull : μ (⋂ n, bad (D n)) = 0 := by
    apply measure_mono_null hI
    apply measure_mono_null (t := {ω | sourcePaths hB H ω j ⟨0, le_rfl, bot_le⟩ ≠ 0})
    · intro ω hω h0
      simp only [mem_ofPred_eq, h0, abs_zero] at hω
      linarith
    · exact ae_iff.mp hstart
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hm (D n)).nullMeasurableSet)
    hDanti ⟨0, measure_ne_top _ _⟩
  rw [hnull] at h
  have hr' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr') η hη
  have h1 := hN N le_rfl
  simp only [Function.comp_apply, ENNReal.toReal_zero, Real.dist_eq, sub_zero] at h1
  refine ⟨D N, lt_min hH (by positivity), min_le_left _ _, fun d hd ↦ ?_⟩
  exact (measureReal_mono (hmono hd)).trans ((le_abs_self _).trans h1.le)

end
end MindFormal.A761WidthSharpness
