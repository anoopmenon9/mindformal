import MindFormal.Tools.BrownianSegmentTube
set_option linter.style.header false

/-! From positive segment tubes to uniform support for continuous translated paths. -/
namespace MindFormal.BrownianTube
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- Every point between the endpoints of a finite increasing grid is in one cell. -/
theorem exists_grid_cell (g : ℕ → ℝ≥0) :
    ∀ n, 0 < n → ∀ t, g 0 ≤ t → t ≤ g n →
      ∃ k < n, g k ≤ t ∧ t ≤ g (k + 1) := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn t ht0 htn
    by_cases hn0 : n = 0
    · subst n
      exact ⟨0, by omega, ht0, htn⟩
    · by_cases ht : t ≤ g n
      · obtain ⟨k, hk, h1, h2⟩ := ih (Nat.pos_of_ne_zero hn0) t ht0 ht
        exact ⟨k, by omega, h1, h2⟩
      · exact ⟨n, Nat.lt_succ_self n, (not_le.mp ht).le, htn⟩

/-- Accumulated endpoint errors and the interpolation error control the full path error. -/
theorem tube_of_segment_errors (x y : ℝ≥0 → ℝ) (g : ℕ → ℝ≥0) (hg : Monotone g)
    (hg0 : g 0 = 0) (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {η r : ℝ} (hη : 0 ≤ η)
    (h0 : x 0 = y 0)
    (he : ∀ k < n, a k * (g (k + 1) - g k : ℝ≥0) = y (g (k + 1)) - y (g k))
    (hx : ∀ k < n, ∀ s ≤ g (k + 1) - g k,
      |x (g k + s) - x (g k) - a k * s| < η)
    (hy : ∀ k < n, ∀ s ≤ g (k + 1) - g k,
      |y (g k + s) - y (g k) - a k * s| ≤ r) :
    ∀ t ≤ g n, |x t-y t| < n * η + r := by
  have hend : ∀ k ≤ n, |x (g k) - y (g k)| ≤ (k : ℝ) * η := by
    intro k
    induction k with
    | zero => intro _; simp [hg0, h0]
    | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      have hp := ih (by omega)
      have hl := hx k hkn (g (k + 1) - g k) le_rfl
      rw [add_tsub_cancel_of_le (hg (Nat.le_succ k)), he k hkn] at hl
      have htri := abs_add_le (x (g (k + 1)) - x (g k)-(y (g (k + 1)) - y (g k)))
        (x (g k) - y (g k))
      have heq : x (g (k + 1)) - x (g k)-(y (g (k + 1)) - y (g k)) +
          (x (g k) - y (g k)) = x (g (k + 1)) - y (g (k + 1)) := by ring
      rw [heq] at htri
      rw [Nat.cast_succ]
      linarith
  intro t ht
  obtain ⟨k, hk, hkt, htk⟩ := exists_grid_cell g n hn t (by rw [hg0]; exact bot_le) ht
  let s := t-g k
  have hs : s ≤ g (k + 1) - g k := tsub_le_tsub_right htk _
  have hsum : g k + s = t := add_tsub_cancel_of_le hkt
  have h1 := hx k hk s hs
  have h2 := hy k hk s hs
  have h3 := hend k hk.le
  rw [hsum] at h1 h2
  have htri := (abs_sub
    (x t-x (g k) - a k * s + (x (g k) - y (g k)))
    (y t-y (g k) - a k * s)).trans
    (add_le_add (abs_add_le (x t-x (g k) - a k * s) (x (g k) - y (g k))) le_rfl)
  have heq : x t-x (g k) - a k * s + (x (g k) - y (g k)) -
      (y t-y (g k) - a k * s) = x t-y t := by ring
  rw [heq] at htri
  have hnk : (k : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_iff.mpr hk
  have hm := mul_le_mul_of_nonneg_right hnk hη
  linarith

/-- **Translated Brownian support.** Every continuous path starting at zero has a
positive uniform tube probability on each finite horizon. In particular this includes
every continuous finite-energy control, with no continuous change of measure assumed. -/
theorem brownian_translatedTube {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (y : ℝ≥0 → ℝ) (hy : Continuous y) (hy0 : y 0 = 0)
    (H : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    0 < μ {ω | ∀ t ≤ H, |B t ω-y t| < ε} := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  by_cases hH : H = 0
  · subst H
    have he : (univ : Set Ω) ≤ᵐ[μ] {ω | ∀ t ≤ 0, |B t ω-y t| < ε} := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω _ t ht
      have ht0 : t = 0 := le_antisymm ht bot_le
      simpa [ht0, hω, hy0] using hε
    exact (by simp : 0 < μ (univ : Set Ω)).trans_le (measure_mono_ae he)
  have hHpos : 0 < H := pos_iff_ne_zero.mpr hH
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hy.continuousOn)
    (ε/4) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt ((H : ℝ)/δ)
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := (div_pos (by exact_mod_cast hHpos) hδ).trans hn
    exact_mod_cast this
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  let d : ℝ≥0 := H / n
  have hd : 0 < d := div_pos hHpos (by exact_mod_cast hnpos)
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hdδ : (d : ℝ) < δ := by
    change (H : ℝ) / (n : ℝ) < δ
    apply (div_lt_iff₀ hnr).mpr
    have h := (div_lt_iff₀ hδ).mp hn
    nlinarith
  let g : ℕ → ℝ≥0 := fun k ↦ k*d
  have hg : StrictMono g := fun i j hij ↦
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) hd
  have hg0 : g 0 = 0 := by simp [g]
  have hgn : g n = H := by
    dsimp [g, d]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hnpos.ne' : (n : ℝ≥0) ≠ 0)]
  have hstep (k) : g (k + 1) = g k+d := by simp [g, Nat.cast_add, add_mul]
  have hgap (k) : g (k + 1) - g k = d := by rw [hstep, add_tsub_cancel_left]
  have hos (k) (hk : k < n) (s : ℝ≥0) (hs : s ≤ d) :
      |y (g k + s) - y (g k)| < ε/4 := by
    have hkg : g (k + 1) ≤ H := hgn ▸ hg.monotone (Nat.succ_le_iff.mpr hk)
    have hks : g k + s ≤ H :=
      (add_le_add le_rfl hs).trans ((hstep k).symm ▸ hkg)
    have hdist : dist (g k + s) (g k) < δ := by
      change |((g k + s : ℝ≥0) : ℝ) - (g k : ℝ)| < δ
      simpa only [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg s.coe_nonneg]
        using (show (s : ℝ) ≤ d from hs).trans_lt hdδ
    exact hosc _ ⟨bot_le, hks⟩ _
      ⟨bot_le, (hg.monotone hk.le).trans_eq hgn⟩ hdist
  let a := fun k ↦ (y (g (k + 1)) - y (g k))/(d : ℝ)
  have ha (k) (hk : k < n) :
      a k * (g (k + 1) - g k : ℝ≥0) = y (g (k + 1)) - y (g k) := by
    rw [hgap]
    exact div_mul_cancel₀ _ hdr.ne'
  have hinterp (k) (hk : k < n) (s : ℝ≥0) (hs : s ≤ g (k + 1) - g k) :
      |y (g k + s) - y (g k) - a k * s| ≤ ε/2 := by
    rw [hgap] at hs
    have hy1 := hos k hk s hs
    have hy2 := hos k hk d le_rfl
    rw [← hstep] at hy2
    have hterm : |a k * s| ≤ |y (g (k + 1)) - y (g k)| := by
      change |((y (g (k + 1)) - y (g k))/(d : ℝ))*(s : ℝ)| ≤ _
      rw [abs_mul, abs_div, abs_of_pos hdr, abs_of_nonneg s.coe_nonneg]
      calc _ = |y (g (k + 1)) - y (g k)| * ((s : ℝ)/d) := by ring
           _ ≤ |y (g (k + 1)) - y (g k)| * 1 :=
             mul_le_mul_of_nonneg_left ((div_le_one hdr).mpr hs) (abs_nonneg _)
           _ = _ := mul_one _
    have ht := abs_sub (y (g k + s) - y (g k)) (a k * s)
    linarith
  let η : ℝ := ε/(2*n)
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hnr)
  have hηn : (n : ℝ)*η+ε/2 = ε := by
    dsimp [η]
    field_simp
    ring
  have hp := brownian_segmentTube hB g hg a (fun _ ↦ η) (fun _ ↦ hη) n
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0 hx t ht
  have h := tube_of_segment_errors (fun s ↦ B s ω) y g hg.monotone hg0 a hnpos hη.le
    (h0.trans hy0.symm) ha hx hinterp t (hgn ▸ ht)
  rwa [hηn] at h

/-- Every finite family of continuous source controls starting at zero has a positive
joint uniform tube probability. The actual source-path independence is used. -/
theorem joint_brownian_translatedTube {J : Type*} [Finite J]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j ω ↦ fun t ↦ B j t ω) μ)
    (y : J → ℝ≥0 → ℝ) (hy : ∀ j, Continuous (y j)) (hy0 : ∀ j, y j 0 = 0)
    (T : ℝ≥0) (ε : J → ℝ) (hε : ∀ j, 0 < ε j) :
    0 < μ {ω | ∀ j t, t ≤ T → |B j t ω - y j t| < ε j} := by
  let := Fintype.ofFinite J
  let D := fun j ↦ (hB j).toIsPreBrownianReal.mk (B j)
  have hD (j) := (hB j).toIsPreBrownianReal.isBrownianReal_mk
  have hc (j) := (hB j).toIsPreBrownianReal.continuous_mk
  have hi : iIndepFun (fun j ω ↦ fun t ↦ D j t ω) μ := by
    apply hind.congr
    intro j
    filter_upwards [(hB j).mk_ae_forall_eq] with ω hω
    exact funext fun t ↦ (hω t).symm
  let X := fun j ↦ horizonPath (D j) (hc j) T
  let L : J → C(Icc (0 : ℝ≥0) T, ℝ) :=
    fun j ↦ ⟨fun t ↦ y j t, (hy j).comp continuous_subtype_val⟩
  have hiX : iIndepFun X μ := by
    rw [iIndepFun_iff_iIndep]
    apply iIndep_of_iIndep_of_le hi.iIndep
    intro j
    let : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t ↦ D j t ω) inferInstance
    apply Measurable.comap_le
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (measurable_pi_apply (t : ℝ≥0)).comp (show Measurable
      (fun ω t ↦ D j t ω) from Measurable.of_comap_le le_rfl)
  let A := fun j ↦ {ω | ‖X j ω - L j‖ < ε j}
  have hAm (j) : MeasurableSet[MeasurableSpace.comap (X j) inferInstance] (A j) :=
    (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const).measurableSet.preimage
      (Measurable.of_comap_le le_rfl)
  have he (j) : A j = {ω | ∀ t ≤ T, |D j t ω - y j t| < ε j} := by
    ext ω
    change ‖X j ω - L j‖ < ε j ↔ _
    rw [ContinuousMap.norm_lt_iff _ (hε j)]
    constructor
    · intro h t ht
      exact h ⟨t, bot_le, ht⟩
    · intro h t
      exact h t t.2.2
  have hp : 0 < μ (⋂ j, A j) := by
    rw [hiX.meas_iInter hAm]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [he]
    exact (brownian_translatedTube (hD j) (y j) (hy j) (hy0 j) T (hε j)).ne'
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_all_iff.mpr fun j ↦ (hB j).mk_ae_forall_eq] with ω hω h j t ht
  have hj := Set.mem_iInter.mp h j
  rw [he] at hj
  rw [← hω j t]
  exact hj t ht

end
end MindFormal.BrownianTube
