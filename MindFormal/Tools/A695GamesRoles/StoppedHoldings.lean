import MindFormal.Tools.GroupsWorld.RowRiemann
import MindFormal.Tools.GroupsWorld.RowStopping

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld ItoFiltration
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian MathFin.ItoIntegralRiemannBridge
open scoped NNReal ENNReal

variable {Ω : Type*}

/-- The unique partition cell retains its strict left endpoint. This is
needed for predictable holdings: their paths have left limits at trades. -/
theorem left_cell (T : ℝ≥0) (n : ℕ) (hn : 0 < n) (s : ℝ≥0) (hs : s ∈ Ioc 0 T) :
    ∃ k < n, s ∈ Ioc (unifPart T n k) (unifPart T n (k+1)) := by
  have hlast : unifPart T n n = T := by
    have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [unifPart, div_self hn', one_mul]
  have hex : ∃ k, s ≤ unifPart T n (k+1) :=
    ⟨n-1, by rw [Nat.sub_add_cancel hn, hlast]; exact hs.2⟩
  let k := Nat.find hex
  have hk : k ≤ n-1 := Nat.find_le (by rw [Nat.sub_add_cancel hn, hlast]; exact hs.2)
  refine ⟨k, by omega, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos k with h0 | hp
  · simpa [h0, unifPart] using hs.1
  · have hmin := Nat.find_min hex (m := k-1) (Nat.sub_lt hp one_pos)
    have he : k-1+1 = k := by omega
    rw [he] at hmin
    exact not_le.mp hmin

theorem stepWeight_cell (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (n k : ℕ)
    (hk : k < n) {s : ℝ≥0} (hs : s ∈ Ioc (unifPart T n k) (unifPart T n (k+1)))
    (ω : Ω) : stepWeight T w n (s,ω) = w (unifPart T n k) ω := by
  classical
  rw [stepWeight, Finset.sum_eq_single k]
  · exact indicator_of_mem hs _
  · intro j _ hj
    apply indicator_of_notMem
    have hd := (unifPart_mono T n).pairwise_disjoint_on_Ioc_succ hj
    exact fun hm ↦ Set.disjoint_left.mp hd hm hs
  · exact fun h ↦ (h (Finset.mem_range.mpr hk)).elim

theorem tendsto_stepWeight_left (T : ℝ≥0) {w : ℝ≥0 → Ω → ℝ} {z : ℝ≥0 × Ω}
    (hz : z.1 ∈ Ioc 0 T) (hw : ContinuousWithinAt (fun t ↦ w t z.2) (Iic z.1) z.1) :
    Tendsto (fun n ↦ stepWeight T w n z) atTop (𝓝 (w z.1 z.2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp hw ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt ((T:ℝ)/δ)
  refine ⟨max K 1, fun n hn ↦ ?_⟩
  have hn0 : 0 < n := one_pos.trans_le ((le_max_right _ _).trans hn)
  obtain ⟨k,hk,hs⟩ := left_cell T n hn0 z.1 hz
  rw [stepWeight_cell T w n k hk hs z.2]
  apply hc hs.1.le
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hs.1.le)), neg_sub]
  have hgap : (unifPart T n (k+1):ℝ)-unifPart T n k = (T:ℝ)/n := by
    simp only [unifPart]; push_cast; field_simp; ring
  have hs' : (z.1:ℝ) ≤ unifPart T n (k+1) := by exact_mod_cast hs.2
  have hd : (T:ℝ)/n < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn0),mul_comm]
    exact (div_lt_iff₀ hδ).mp (hK.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hn)))
  linarith

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

theorem tendsto_stepMul_left [IsFiniteMeasure μ] (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (hc : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ w s ω) (Set.Iic t) t)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    Tendsto (fun n ↦ stepMul T w hw.stronglyAdapted hC n f) atTop
      (𝓝 (mulWeight T w hw hC f)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hsupp : ∀ᵐ z ∂predMeasure ℱ μ T, z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) := by
    rw [predMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ)
  have hconv : ∀ᵐ z ∂predMeasure ℱ μ T,
      Tendsto (fun n ↦ stepWeight T w n z) atTop (𝓝 (w z.1 z.2)) := by
    have hm : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.1 ∈ Set.Ioc 0 T →
        Tendsto (fun n ↦ stepWeight T w n z) atTop (𝓝 (w z.1 z.2))} := by
      have hs : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.1 ∈ Set.Ioc 0 T} := by
        convert measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ using 1
        ext z
        simp
      exact hs.himp (measurableSet_tendsto_fun (l := atTop)
        (fun n ↦ measurable_stepWeight T hw.stronglyAdapted n) hw.measurable)
    filter_upwards [ae_predMeasure_of_ae_forall T hm
      (hc.mono fun ω hω t ht ↦ tendsto_stepWeight_left T ht (hω t ht)), hsupp] with z hz hzT
    exact hz hzT.1
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  have hbound : MemLp (fun z ↦ C * ‖f z‖) 2 (predMeasure ℱ μ T) :=
    (Lp.memLp f).norm.const_mul C
  refine MathFin.tendsto_eLpNorm_sub_of_dominated_convergence
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun z ↦ C * ‖f z‖)
    (fun n ↦ (Lp.aestronglyMeasurable (stepMul T w hw.stronglyAdapted hC n f))) hbound
    (fun n ↦ ?_) ?_
  · filter_upwards [coeFn_stepMul T w hw.stronglyAdapted hC n f] with z hz
    rw [hz, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_eq_abs _).trans_le (abs_stepWeight_le T hC n z)) (norm_nonneg _)
  · filter_upwards [hconv, ae_all_iff.mpr (fun n ↦ coeFn_stepMul T w hw.stronglyAdapted hC n f),
      coeFn_mulWeight T w hw hC f] with z hz hs hg
    simp_rw [hs, hg]
    exact hz.mul_const (f z)


theorem rowStep_tendsto_left [IsFiniteMeasure μ] (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (hc : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ w s ω) (Set.Iic t) t)
    (f : OriginalRow ℱ μ T J) :
    Tendsto (rowStep T w hw.stronglyAdapted hC f) atTop (𝓝 (rowWeight T w hw hC f)) := by
  apply mapRow_tendsto T _ _ f (2 * C)
  · intro j
    exact tendsto_stepMul_left T w hw hC hc (f j)
  · intro n j
    calc
      _ ≤ ‖stepMul T w hw.stronglyAdapted hC n (f j)‖ + ‖mulWeight T w hw hC (f j)‖ :=
        norm_sub_le _ _
      _ ≤ C * ‖f j‖ + C * ‖f j‖ := add_le_add
        (stepMul_norm_le T w hw.stronglyAdapted hC (f j) n)
        (mulWeight_norm_le T w hw hC (f j))
      _ = _ := by ring


variable [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}

theorem rowRiemannSum_tendsto_left (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : IsStronglyPredictable ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (hc : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ w s ω) (Set.Iic t) t)
    (f : OriginalRow ℱ μ T J) :
    TendstoInMeasure μ (rowRiemannSum (rowCont hB T f) w T) atTop
      (rowCont hB T (rowWeight T w hw hC f) T) := by
  have hLp := ((rowIntegral hB T).continuous.tendsto _).comp
    (rowStep_tendsto_left T w hw hC hc f)
  have h := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hLp)
  exact h.congr (fun n ↦ rowIntegral_step hB T w hw.stronglyAdapted hC f n)
    (rowCont_terminal hB T (rowWeight T w hw hC f)).symm

end
end MindFormal.A695GamesRoles
