import MindFormal.Tools.StieltjesTimeIntegral
import MindFormal.Tools.OwnNoiseToolkit.FVLocality
import MindFormal.Tools.GroupsWorld.WeightedSemimartingale
set_option linter.style.header false

/-! Three pathwise facts about the finite-horizon Stieltjes integral that the
twice-applied Dynkin identity uses: it is additive in the integrator; an
integrator frozen at a cut does not see the integrand after the cut; and a
nondecreasing integrator that is flat wherever the integrand is nonzero (a
floor push against an integrand that vanishes on the floor) integrates to
zero. All three are proved from the uniform right-endpoint sums. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory Filter Topology Set
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian
open StieltjesParts
open scoped NNReal ENNReal

/-- The uniform right-endpoint sum of `∫ g dw` on `[0,T]`. -/
def rsum (T : ℝ≥0) (w g : ℝ≥0 → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, g (unifPart T n (k + 1)) *
    (w (unifPart T n (k + 1)) - w (unifPart T n k))

theorem tendsto_rsum (T : ℝ≥0) {w g : ℝ≥0 → ℝ} (hw : BoundedVariationOn w (Icc 0 T))
    (hc : ContinuousOn w (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    Tendsto (rsum T w g) atTop (𝓝 (localIntegral T w g)) :=
  tendsto_right_sums_local T w g hw hc hg

theorem unifPart_cell (T : ℝ≥0) (n k : ℕ) :
    (unifPart T n (k + 1) : ℝ) - unifPart T n k = (T : ℝ) / n := by
  simp only [unifPart, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
  push_cast
  ring

theorem unifPart_mem (T : ℝ≥0) {n k : ℕ} (hk : k ≤ n) : unifPart T n k ∈ Icc 0 T :=
  ⟨bot_le, unifPart_le_T hk⟩

/-- The sum of the absolute increments over the uniform partition is at most the variation. -/
theorem sum_abs_le_variation (T : ℝ≥0) {w : ℝ≥0 → ℝ} (hw : BoundedVariationOn w (Icc 0 T))
    (n : ℕ) :
    ∑ k ∈ Finset.range n, |w (unifPart T n (k + 1)) - w (unifPart T n k)| ≤
      (eVariationOn w (Icc 0 T)).toReal := by
  let u : ℕ → ℝ≥0 := fun i ↦ unifPart T n (min i n)
  have hu : Monotone u := fun i j hij ↦ unifPart_mono T n (min_le_min_right n hij)
  have hus : ∀ i, u i ∈ Icc 0 T := fun i ↦ unifPart_mem T (min_le_right i n)
  have h := eVariationOn.sum_le (f := w) (n := n) hu hus
  have heq : ∑ k ∈ Finset.range n, |w (unifPart T n (k + 1)) - w (unifPart T n k)| =
      (∑ k ∈ Finset.range n, edist (w (u (k + 1))) (w (u k))).toReal := by
    rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k + 1 ≤ n := Finset.mem_range.mp hk
    simp only [u, min_eq_left hk', min_eq_left (Nat.le_of_succ_le hk'), edist_dist,
      Real.dist_eq]
    rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [heq]
  exact ENNReal.toReal_mono hw h

/-- A sum whose terms are each at most `ε` times the absolute increment is at most `ε` times the
variation. -/
theorem abs_sum_le_of_terms (T : ℝ≥0) {w : ℝ≥0 → ℝ} (hw : BoundedVariationOn w (Icc 0 T))
    (n : ℕ) (a : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k < n, |a k| ≤ ε * |w (unifPart T n (k + 1)) - w (unifPart T n k)|) :
    |∑ k ∈ Finset.range n, a k| ≤ ε * (eVariationOn w (Icc 0 T)).toReal := by
  calc |∑ k ∈ Finset.range n, a k| ≤ ∑ k ∈ Finset.range n, |a k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, ε * |w (unifPart T n (k + 1)) - w (unifPart T n k)| :=
        Finset.sum_le_sum fun k hk ↦ h k (Finset.mem_range.mp hk)
    _ = ε * ∑ k ∈ Finset.range n, |w (unifPart T n (k + 1)) - w (unifPart T n k)| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ε * (eVariationOn w (Icc 0 T)).toReal :=
        mul_le_mul_of_nonneg_left (sum_abs_le_variation T hw n) hε

/-- If, for every `ε`, eventually every term of a sequence of sums is bounded by `ε` times the
increments, the sums tend to zero. -/
theorem tendsto_zero_of_terms (T : ℝ≥0) {w : ℝ≥0 → ℝ} (hw : BoundedVariationOn w (Icc 0 T))
    (a : ℕ → ℕ → ℝ)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ k < n,
      |a n k| ≤ ε * |w (unifPart T n (k + 1)) - w (unifPart T n k)|) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a n k) atTop (𝓝 0) := by
  set V := (eVariationOn w (Icc 0 T)).toReal
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨N, hN⟩ := (h (ε / (2 * (V + 1))) (by positivity)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  refine (abs_sum_le_of_terms T hw n (a n) (by positivity) (hN n hn)).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- Uniform continuity on `[0,T]` in the form used for partition cells. -/
theorem cell_close (T : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : ContinuousOn g (Icc 0 T)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ s' ∈ Icc 0 T,
      |(s : ℝ) - s'| ≤ (T : ℝ) / n → |g s - g s'| < ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hg
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn s hs s' hs' hss
  have hn0 : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (Nat.le_add_left 1 N) hn
    linarith
  have hlt : (T : ℝ) / n < δ := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast le_trans (Nat.le_succ N) hn
    nlinarith
  have hd := hδu s hs s' hs' (by
    rw [NNReal.dist_eq]
    exact hss.trans_lt hlt)
  rwa [Real.dist_eq] at hd

/-- **Additivity in the integrator.** -/
theorem localIntegral_add (T : ℝ≥0) {w v g : ℝ≥0 → ℝ}
    (hw : BoundedVariationOn w (Icc 0 T)) (hwc : ContinuousOn w (Icc 0 T))
    (hv : BoundedVariationOn v (Icc 0 T)) (hvc : ContinuousOn v (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) :
    localIntegral T (fun s ↦ w s + v s) g = localIntegral T w g + localIntegral T v g := by
  have hs : BoundedVariationOn (fun s ↦ w s + v s) (Icc 0 T) :=
    GroupsWorld.boundedVariationOn_add_real hw hv
  have h1 := tendsto_rsum T hs (hwc.add hvc) hg
  have h2 := (tendsto_rsum T hw hwc hg).add (tendsto_rsum T hv hvc hg)
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  simp only [rsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- **An integrator frozen at the cut `c` does not see the integrand after `c`.** -/
theorem localIntegral_frozen_congr (T : ℝ≥0) {c : ℝ≥0} (hcT : c ≤ T) {w g h : ℝ≥0 → ℝ}
    (hw : BoundedVariationOn w (Icc 0 T)) (hwc : ContinuousOn w (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T))
    (hgh : ∀ s ≤ c, g s = h s) :
    localIntegral T (fun s ↦ w (min s c)) g = localIntegral T (fun s ↦ w (min s c)) h := by
  set W : ℝ≥0 → ℝ := fun s ↦ w (min s c)
  have hmap : MapsTo (fun s : ℝ≥0 ↦ min s c) (Icc 0 T) (Icc 0 T) :=
    fun s _ ↦ ⟨bot_le, (min_le_right s c).trans hcT⟩
  have hW : BoundedVariationOn W (Icc 0 T) :=
    ne_top_of_le_ne_top hw (eVariationOn.comp_le_of_monotoneOn w (fun s ↦ min s c)
      (fun _ _ _ _ hab ↦ min_le_min_right c hab) hmap)
  have hWc : ContinuousOn W (Icc 0 T) :=
    hwc.comp (continuous_id.min continuous_const).continuousOn hmap
  have hlim := (tendsto_rsum T hW hWc hg).sub (tendsto_rsum T hW hWc hh)
  have hzero : Tendsto (fun n ↦ rsum T W g n - rsum T W h n) atTop (𝓝 0) := by
    have hd : ContinuousOn (fun s ↦ g s - h s) (Icc 0 T) := hg.sub hh
    refine (tendsto_zero_of_terms T hW (fun n k ↦ (g (unifPart T n (k + 1)) -
      h (unifPart T n (k + 1))) * (W (unifPart T n (k + 1)) - W (unifPart T n k))) ?_).congr
      fun n ↦ ?_
    · intro ε hε
      filter_upwards [cell_close T hd hε] with n hn k hk
      rw [abs_mul]
      by_cases hz : W (unifPart T n (k + 1)) - W (unifPart T n k) = 0
      · rw [hz, abs_zero, mul_zero, mul_zero]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases h1 : unifPart T n (k + 1) ≤ c
      · rw [hgh _ h1, sub_self, abs_zero]
        exact hε.le
      have h0 : unifPart T n k < c := by
        by_contra h0
        push Not at h0
        apply hz
        simp only [W, min_eq_right h0, min_eq_right (h0.trans (unifPart_mono T n
          (Nat.le_succ k)))]
        ring
      push Not at h1
      have hb := hn (unifPart T n (k + 1)) (unifPart_mem T hk) c ⟨bot_le, hcT⟩ (by
        rw [abs_le]
        have hc1 := unifPart_cell T n k
        have h0' : (unifPart T n k : ℝ) < c := by exact_mod_cast h0
        have h1' : (c : ℝ) < unifPart T n (k + 1) := by exact_mod_cast h1
        constructor <;> linarith)
      rw [hgh c le_rfl, sub_self, sub_zero] at hb
      exact hb.le
    · simp only [rsum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
  have := tendsto_nhds_unique hlim hzero
  linarith

/-- **A nondecreasing integrator that is flat wherever the integrand is nonzero integrates to
zero.** This is the floor push against an integrand vanishing on the floor. -/
theorem localIntegral_flat_zero (T : ℝ≥0) {w g : ℝ≥0 → ℝ}
    (hmono : MonotoneOn w (Icc 0 T)) (hwc : ContinuousOn w (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T))
    (hflat : ∀ u v, u ≤ v → v ≤ T → (∀ r ∈ Icc u v, g r ≠ 0) → w u = w v) :
    localIntegral T w g = 0 := by
  have hw : BoundedVariationOn w (Icc 0 T) := by
    have h := hmono.eVariationOn_eq (left_mem_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ T))
      (right_mem_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ T))
    rw [inter_self] at h
    change eVariationOn w (Icc 0 T) ≠ ⊤
    rw [h]
    exact ENNReal.ofReal_ne_top
  refine tendsto_nhds_unique (tendsto_rsum T hw hwc hg)
    (tendsto_zero_of_terms T hw _ fun ε hε ↦ ?_)
  filter_upwards [cell_close T hg hε] with n hn k hk
  rw [abs_mul]
  by_cases hz : w (unifPart T n (k + 1)) - w (unifPart T n k) = 0
  · rw [hz, abs_zero, mul_zero, mul_zero]
  have hex : ∃ r ∈ Icc (unifPart T n k) (unifPart T n (k + 1)), g r = 0 := by
    by_contra hne
    push Not at hne
    exact hz (sub_eq_zero.mpr (hflat _ _ (unifPart_mono T n (Nat.le_succ k))
      (unifPart_le_T hk) hne).symm)
  obtain ⟨r, hr, hgr⟩ := hex
  have hrT : r ∈ Icc 0 T := ⟨bot_le, hr.2.trans (unifPart_le_T hk)⟩
  have hb := hn _ (unifPart_mem T hk) r hrT (by
    rw [abs_le]
    have hc1 := unifPart_cell T n k
    have h1 : (unifPart T n k : ℝ) ≤ r := by exact_mod_cast hr.1
    have h2 : (r : ℝ) ≤ unifPart T n (k + 1) := by exact_mod_cast hr.2
    constructor <;> linarith)
  rw [hgr, sub_zero] at hb
  exact mul_le_mul_of_nonneg_right hb.le (abs_nonneg _)

end
end MindFormal.A783TwiceDynkin
