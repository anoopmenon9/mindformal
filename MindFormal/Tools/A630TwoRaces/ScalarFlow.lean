import MindFormal.Tools.ReflectedODE
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option linter.style.header false

/-! Generic scalar ODE gluing and monotone-equilibrium convergence,
restated in the Tools layer for the parameterized D8 construction.
The proofs use only the installed Tools solver and Mathlib calculus. -/
namespace MindFormal.A630TwoRaces
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal

structure ScalarSolution (F : ℝ → ℝ) (x : ℝ → ℝ) : Prop where
  continuous : ContinuousOn x (Ici 0)
  right : ∀ t, 0 ≤ t → HasDerivWithinAt x (F (x t)) (Ici t) t
  inner : ∀ t, 0 < t → HasDerivAt x (F (x t)) t

section Engine

variable {F : ℝ → ℝ} {K : ℝ≥0}

def scalarField (F : ℝ → ℝ) : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ F (z 0)

theorem scalarField_lipschitz (hF : LipschitzWith K F) : LipschitzWith K (scalarField F) := by
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  rw [dist_pi_le_iff (by positivity)]
  intro i
  calc dist (scalarField F z i) (scalarField F z' i) = dist (F (z 0)) (F (z' 0)) := rfl
    _ ≤ K * dist (z 0) (z' 0) := hF.dist_le_mul _ _
    _ ≤ K * dist z z' := mul_le_mul_of_nonneg_left (dist_le_pi_dist z z' 0) K.coe_nonneg

def horizonSolution (hF : LipschitzWith K F) (y0 : ℝ) (n : ℕ) :
    C(HorizonTime ((n : ℝ≥0) : ℝ), Fin 1 → ℝ) :=
  (reflectedODE_global_lipschitz (n : ℝ≥0).coe_nonneg (fun _ ↦ false) (scalarField F)
    (scalarField_lipschitz hF) (fun _ ↦ y0) 0).exists.choose

def horizonPath (hF : LipschitzWith K F) (y0 : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (horizonSolution hF y0 n).IccExtend ((n : ℝ≥0).coe_nonneg) t 0

theorem horizonPath_continuous (hF : LipschitzWith K F) (y0 : ℝ) (n : ℕ) :
    Continuous (horizonPath hF y0 n) :=
  (continuous_apply 0).comp ((horizonSolution hF y0 n).IccExtend ((n : ℝ≥0).coe_nonneg)).continuous

theorem horizonPath_integral (hF : LipschitzWith K F) (y0 : ℝ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 (n : ℝ)) :
    horizonPath hF y0 n t = y0 + ∫ s in (0 : ℝ)..t, F (horizonPath hF y0 n s) := by
  have hfix := (reflectedODE_global_lipschitz (n : ℝ≥0).coe_nonneg (fun _ ↦ false)
    (scalarField F) (scalarField_lipschitz hF) (fun _ ↦ y0) 0).exists.choose_spec
  have hn : (0 : ℝ) ≤ ((n : ℝ≥0) : ℝ) := (n : ℝ≥0).coe_nonneg
  have ht' : t ∈ Icc 0 ((n : ℝ≥0) : ℝ) := by simpa using ht
  set x := horizonSolution hF y0 n with hx
  have hval : x ⟨t, ht'⟩ 0 = y0 + (∫ s in (0 : ℝ)..t, scalarField F (x.IccExtend hn s)) 0 := by
    have h := congrFun (DFunLike.congr_fun hfix ⟨t, ht'⟩) 0
    change _ = x ⟨t, ht'⟩ 0 at h
    rw [← h]
    simp only [reflectedPicard, productReflection, pathCoordinate, reflectedInput, hx,
      horizonSolution]
    simp
  have hint : IntervalIntegrable (fun s ↦ scalarField F (x.IccExtend hn s)) MeasureTheory.volume
      0 t := ((scalarField_lipschitz hF).continuous.comp
        (x.IccExtend hn).continuous).intervalIntegrable _ _
  let proj : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hc := proj.intervalIntegral_comp_comm hint
  change (∫ s in (0 : ℝ)..t, scalarField F (x.IccExtend hn s) 0) =
    (∫ s in (0 : ℝ)..t, scalarField F (x.IccExtend hn s)) 0 at hc
  unfold horizonPath
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht', hval, ← hc]
  rfl

end Engine

section Glue

variable {F : ℝ → ℝ} {K : ℝ≥0}

theorem horizonPath_zero (hF : LipschitzWith K F) (y0 : ℝ) (n : ℕ) :
    horizonPath hF y0 n 0 = y0 := by
  rw [horizonPath_integral hF y0 n ⟨le_rfl, Nat.cast_nonneg n⟩]
  simp

theorem horizonPath_primitive_deriv (hF : LipschitzWith K F) (y0 : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ y0 + ∫ u in (0 : ℝ)..s, F (horizonPath hF y0 n u))
      (F (horizonPath hF y0 n t)) t :=
  ((hF.continuous.comp (horizonPath_continuous hF y0 n)).integral_hasStrictDerivAt 0 t
    |>.hasDerivAt).const_add y0

theorem horizonPath_hasDerivAt (hF : LipschitzWith K F) (y0 : ℝ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo 0 (n : ℝ)) :
    HasDerivAt (horizonPath hF y0 n) (F (horizonPath hF y0 n t)) t := by
  refine (horizonPath_primitive_deriv hF y0 n t).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact horizonPath_integral hF y0 n ⟨hs.1.le, hs.2.le⟩

theorem horizonPath_hasDerivWithinAt (hF : LipschitzWith K F) (y0 : ℝ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ico 0 (n : ℝ)) :
    HasDerivWithinAt (horizonPath hF y0 n) (F (horizonPath hF y0 n t)) (Ici t) t := by
  refine (horizonPath_primitive_deriv hF y0 n t).hasDerivWithinAt.congr_of_eventuallyEq ?_
    (horizonPath_integral hF y0 n ⟨ht.1, ht.2.le⟩)
  filter_upwards [Ico_mem_nhdsGE ht.2] with s hs
  exact horizonPath_integral hF y0 n ⟨ht.1.trans hs.1, hs.2.le⟩

theorem horizonPath_consistent (hF : LipschitzWith K F) (y0 : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    ∀ t ∈ Icc 0 (n : ℝ), horizonPath hF y0 n t = horizonPath hF y0 m t := by
  have hm : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ univ) (K := K)
  · exact fun _ _ ↦ hF.lipschitzOnWith
  · exact (horizonPath_continuous hF y0 n).continuousOn
  · exact fun t ht ↦ horizonPath_hasDerivWithinAt hF y0 n ht
  · exact fun _ _ ↦ mem_univ _
  · exact (horizonPath_continuous hF y0 m).continuousOn
  · exact fun t ht ↦ horizonPath_hasDerivWithinAt hF y0 m ⟨ht.1, ht.2.trans_le hm⟩
  · exact fun _ _ ↦ mem_univ _
  · rw [horizonPath_zero, horizonPath_zero]

def globalPath (hF : LipschitzWith K F) (y0 : ℝ) (t : ℝ) : ℝ :=
  horizonPath hF y0 (⌈t⌉₊ + 1) t

theorem globalPath_eq (hF : LipschitzWith K F) (y0 : ℝ) {n : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (n : ℝ)) :
    globalPath hF y0 t = horizonPath hF y0 n t := by
  unfold globalPath
  have hN : t ≤ ((⌈t⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil t]
  rcases le_total n (⌈t⌉₊ + 1) with h | h
  · exact (horizonPath_consistent hF y0 h t ht).symm
  · exact horizonPath_consistent hF y0 h t ⟨ht.1, hN⟩

theorem globalPath_solution (hF : LipschitzWith K F) (y0 : ℝ) :
    ScalarSolution F (globalPath hF y0) ∧ globalPath hF y0 0 = y0 := by
  have big (t : ℝ) : t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil t]
  have right : ∀ t, 0 ≤ t → HasDerivWithinAt (globalPath hF y0)
      (F (globalPath hF y0 t)) (Ici t) t := by
    intro t ht
    have h := horizonPath_hasDerivWithinAt hF y0 (⌈t⌉₊ + 1) ⟨ht, big t⟩
    rw [← globalPath_eq hF y0 ⟨ht, (big t).le⟩] at h
    refine h.congr_of_eventuallyEq ?_ (globalPath_eq hF y0 ⟨ht, (big t).le⟩)
    filter_upwards [Ico_mem_nhdsGE (big t)] with s hs
    exact globalPath_eq hF y0 ⟨ht.trans hs.1, hs.2.le⟩
  have inner : ∀ t, 0 < t → HasDerivAt (globalPath hF y0) (F (globalPath hF y0 t)) t := by
    intro t ht
    have h := horizonPath_hasDerivAt hF y0 (⌈t⌉₊ + 1) ⟨ht, big t⟩
    rw [← globalPath_eq hF y0 ⟨ht.le, (big t).le⟩] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht (big t)] with s hs
    exact globalPath_eq hF y0 ⟨hs.1.le, hs.2.le⟩
  refine ⟨⟨fun t ht ↦ ?_, right, inner⟩, ?_⟩
  · rcases (mem_Ici.mp ht).lt_or_eq with h | h
    · exact (inner t h).continuousAt.continuousWithinAt
    · subst h
      exact (right 0 le_rfl).continuousWithinAt
  · rw [globalPath_eq hF y0 (n := 1) ⟨le_rfl, by norm_num⟩, horizonPath_zero]

theorem scalarSolution_unique (hF : LipschitzWith K F) {x y : ℝ → ℝ}
    (hx : ScalarSolution F x) (hy : ScalarSolution F y) (h0 : x 0 = y 0) :
    ∀ t, 0 ≤ t → x t = y t := by
  intro t ht
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ univ) (K := K)
    (fun _ _ ↦ hF.lipschitzOnWith) (hx.continuous.mono Icc_subset_Ici_self)
    (fun s hs ↦ hx.right s hs.1) (fun _ _ ↦ mem_univ _)
    (hy.continuous.mono Icc_subset_Ici_self) (fun s hs ↦ hy.right s hs.1)
    (fun _ _ ↦ mem_univ _) h0 ⟨ht, le_rfl⟩

theorem scalarSolution_equilibrium (hF : LipschitzWith K F) {x : ℝ → ℝ} (hx : ScalarSolution F x)
    {e : ℝ} (he : F e = 0) (h0 : x 0 = e) : ∀ t, 0 ≤ t → x t = e := by
  have hc : ScalarSolution F (fun _ ↦ e) :=
    ⟨continuousOn_const, fun t _ ↦ by rw [he]; exact hasDerivWithinAt_const _ _ _,
      fun t _ ↦ by rw [he]; exact hasDerivAt_const _ _⟩
  exact scalarSolution_unique hF hx hc h0

theorem scalarSolution_no_crossing (hF : LipschitzWith K F) {x : ℝ → ℝ} (hx : ScalarSolution F x)
    {e : ℝ} (he : F e = 0) (h0 : x 0 ≠ e) : ∀ t, 0 ≤ t → x t ≠ e := by
  intro t ht hte
  rcases ht.lt_or_eq with htp | htz
  · have heq := ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ F) (s := fun _ ↦ univ) (K := K)
      (f := x) (g := fun _ ↦ e) (a := 0) (b := t)
      (fun _ _ ↦ hF.lipschitzOnWith) (hx.continuous.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hx.inner s hs.1).hasDerivWithinAt) (fun _ _ ↦ mem_univ _)
      continuousOn_const (fun s _ ↦ by rw [he]; exact hasDerivWithinAt_const _ _ _)
      (fun _ _ ↦ mem_univ _) hte
    exact h0 (heq ⟨le_rfl, htp.le⟩)
  · subst htz
    exact h0 hte

theorem scalarSolution_side (hF : LipschitzWith K F) {x : ℝ → ℝ} (hx : ScalarSolution F x)
    {e : ℝ} (he : F e = 0) :
    (e < x 0 → ∀ t, 0 ≤ t → e < x t) ∧ (x 0 < e → ∀ t, 0 ≤ t → x t < e) := by
  constructor
  · intro h0 t ht
    by_contra hle
    push Not at hle
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc' ht (hx.continuous.mono Icc_subset_Ici_self)
      ⟨hle, h0.le⟩
    exact scalarSolution_no_crossing hF hx he (ne_of_gt h0) s hs.1 hse
  · intro h0 t ht
    by_contra hle
    push Not at hle
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc ht (hx.continuous.mono Icc_subset_Ici_self)
      ⟨h0.le, hle⟩
    exact scalarSolution_no_crossing hF hx he (ne_of_lt h0) s hs.1 hse

end Glue

section Convergence

variable {F : ℝ → ℝ} {K : ℝ≥0}

theorem scalarSolution_limit (hFc : Continuous F) {x : ℝ → ℝ} (hx : ScalarSolution F x) {L : ℝ}
    (hL : Tendsto x atTop (𝓝 L)) : F L = 0 := by
  by_contra hne
  have hFL : Tendsto (fun t ↦ F (x t)) atTop (𝓝 (F L)) := hFc.continuousAt.tendsto.comp hL
  have hlo : ∀ᶠ t in atTop, L - 1 < x t := hL.eventually (lt_mem_nhds (by linarith))
  have hhi : ∀ᶠ t in atTop, x t < L + 1 := hL.eventually (gt_mem_nhds (by linarith))
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hev : ∀ᶠ t in atTop, F (x t) < F L / 2 := hFL.eventually (gt_mem_nhds (by linarith))
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((hev.and hlo).and hhi)
    set t1 := max T 0 + 1
    set t2 := t1 + 3 / (-(F L / 2))
    have hc : 0 < -(F L / 2) := by linarith
    have h12 : t1 < t2 := by
      have := div_pos (show (0 : ℝ) < 3 by norm_num) hc
      simp only [t2]
      linarith
    have ht1 : T ≤ t1 := by have := le_max_left T 0; linarith
    have ht10 : 0 < t1 := by have := le_max_right T 0; linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope x (fun t ↦ F (x t)) h12
      (hx.continuous.mono fun s hs ↦ le_trans ht10.le hs.1)
      (fun s hs ↦ hx.inner s (ht10.trans hs.1))
    have hξF := ((hT ξ (ht1.trans hξ.1.le)).1).1
    have h1 := hT t1 ht1
    have h2 := hT t2 (ht1.trans h12.le)
    rw [hslope, div_lt_iff₀ (by linarith)] at hξF
    have : F L / 2 * (t2 - t1) = -3 := by
      simp only [t2]
      field_simp
      ring
    linarith [h1.1.2, h1.2, h2.1.2, h2.2]
  · have hev : ∀ᶠ t in atTop, F L / 2 < F (x t) := hFL.eventually (lt_mem_nhds (by linarith))
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((hev.and hlo).and hhi)
    set t1 := max T 0 + 1
    set t2 := t1 + 3 / (F L / 2)
    have hc : 0 < F L / 2 := by linarith
    have h12 : t1 < t2 := by
      have := div_pos (show (0 : ℝ) < 3 by norm_num) hc
      simp only [t2]
      linarith
    have ht1 : T ≤ t1 := by have := le_max_left T 0; linarith
    have ht10 : 0 < t1 := by have := le_max_right T 0; linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope x (fun t ↦ F (x t)) h12
      (hx.continuous.mono fun s hs ↦ le_trans ht10.le hs.1)
      (fun s hs ↦ hx.inner s (ht10.trans hs.1))
    have hξF := ((hT ξ (ht1.trans hξ.1.le)).1).1
    have h1 := hT t1 ht1
    have h2 := hT t2 (ht1.trans h12.le)
    rw [hslope, lt_div_iff₀ (by linarith)] at hξF
    have : F L / 2 * (t2 - t1) = 3 := by
      simp only [t2]
      field_simp
      ring
    linarith [h1.1.2, h1.2, h2.1.2, h2.2]

theorem scalarSolution_to_lower (hF : LipschitzWith K F) {x : ℝ → ℝ} (hx : ScalarSolution F x)
    {a b : ℝ} (ha : F a = 0) (hb : F b = 0) (hneg : ∀ y ∈ Ioo a b, F y < 0)
    (h0 : x 0 ∈ Ioo a b) : Tendsto x atTop (𝓝 a) := by
  have hin (t : ℝ) (ht : 0 ≤ t) : x t ∈ Ioo a b :=
    ⟨(scalarSolution_side hF hx ha).1 h0.1 t ht, (scalarSolution_side hF hx hb).2 h0.2 t ht⟩
  have hanti : AntitoneOn x (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hx.continuous
    · rw [interior_Ici]
      exact fun t ht ↦ (hx.inner t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hx.inner t ht).deriv]
      exact (hneg _ (hin t (le_of_lt ht))).le
  let z : ℝ → ℝ := fun t ↦ x (max t 0)
  have hz : Antitone z := fun s t hst ↦ hanti (le_max_right s 0) (le_max_right t 0)
    (max_le_max hst le_rfl)
  have hzb : BddBelow (range z) := ⟨a, by rintro _ ⟨t, rfl⟩; exact (hin _ (le_max_right t 0)).1.le⟩
  have hzt := tendsto_atTop_ciInf hz hzb
  have hxz : x =ᶠ[atTop] z := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [z, max_eq_left ht]
  have hxt := hzt.congr' hxz.symm
  have hL := scalarSolution_limit hF.continuous hx hxt
  have hLa : a ≤ ⨅ t, z t := le_ciInf fun t ↦ (hin _ (le_max_right t 0)).1.le
  have hLb : (⨅ t, z t) < b := lt_of_le_of_lt (ciInf_le hzb 0)
    (show z 0 < b by simpa only [z, max_self] using h0.2)
  rcases hLa.lt_or_eq with hlt | heq
  · exact absurd hL (ne_of_lt (hneg _ ⟨hlt, hLb⟩))
  · rw [heq]
    exact hxt

theorem scalarSolution_to_upper (hF : LipschitzWith K F) {x : ℝ → ℝ} (hx : ScalarSolution F x)
    {a b : ℝ} (ha : F a = 0) (hb : F b = 0) (hpos : ∀ y ∈ Ioo a b, 0 < F y)
    (h0 : x 0 ∈ Ioo a b) : Tendsto x atTop (𝓝 b) := by
  have hin (t : ℝ) (ht : 0 ≤ t) : x t ∈ Ioo a b :=
    ⟨(scalarSolution_side hF hx ha).1 h0.1 t ht, (scalarSolution_side hF hx hb).2 h0.2 t ht⟩
  have hmono : MonotoneOn x (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hx.continuous
    · rw [interior_Ici]
      exact fun t ht ↦ (hx.inner t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hx.inner t ht).deriv]
      exact (hpos _ (hin t (le_of_lt ht))).le
  let z : ℝ → ℝ := fun t ↦ x (max t 0)
  have hz : Monotone z := fun s t hst ↦ hmono (le_max_right s 0) (le_max_right t 0)
    (max_le_max hst le_rfl)
  have hzb : BddAbove (range z) := ⟨b, by rintro _ ⟨t, rfl⟩; exact (hin _ (le_max_right t 0)).2.le⟩
  have hzt := tendsto_atTop_ciSup hz hzb
  have hxz : x =ᶠ[atTop] z := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [z, max_eq_left ht]
  have hxt := hzt.congr' hxz.symm
  have hL := scalarSolution_limit hF.continuous hx hxt
  have hLb : (⨆ t, z t) ≤ b := ciSup_le fun t ↦ (hin _ (le_max_right t 0)).2.le
  have hLa : a < ⨆ t, z t := lt_of_lt_of_le
    (show a < z 0 by simpa only [z, max_self] using h0.1) (le_ciSup hzb 0)
  rcases hLb.lt_or_eq with hlt | heq
  · exact absurd hL (ne_of_gt (hpos _ ⟨hLa, hlt⟩))
  · rw [heq] at hxt
    exact hxt

theorem scalarSolution_from_above (hF : LipschitzWith K F) {x : ℝ → ℝ} (hx : ScalarSolution F x)
    {b : ℝ} (hb : F b = 0) (hneg : ∀ y, b < y → F y < 0) (h0 : b < x 0) :
    Tendsto x atTop (𝓝 b) := by
  have hin (t : ℝ) (ht : 0 ≤ t) : b < x t := (scalarSolution_side hF hx hb).1 h0 t ht
  have hanti : AntitoneOn x (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hx.continuous
    · rw [interior_Ici]
      exact fun t ht ↦ (hx.inner t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hx.inner t ht).deriv]
      exact (hneg _ (hin t (le_of_lt ht))).le
  let z : ℝ → ℝ := fun t ↦ x (max t 0)
  have hz : Antitone z := fun s t hst ↦ hanti (le_max_right s 0) (le_max_right t 0)
    (max_le_max hst le_rfl)
  have hzb : BddBelow (range z) := ⟨b, by rintro _ ⟨t, rfl⟩; exact (hin _ (le_max_right t 0)).le⟩
  have hzt := tendsto_atTop_ciInf hz hzb
  have hxz : x =ᶠ[atTop] z := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [z, max_eq_left ht]
  have hxt := hzt.congr' hxz.symm
  have hL := scalarSolution_limit hF.continuous hx hxt
  have hLb : b ≤ ⨅ t, z t := le_ciInf fun t ↦ (hin _ (le_max_right t 0)).le
  rcases hLb.lt_or_eq with hlt | heq
  · exact absurd hL (ne_of_lt (hneg _ hlt))
  · rw [← heq] at hxt
    exact hxt

end Convergence

theorem scalarSolution_from_below {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) {x : ℝ → ℝ}
    (hx : ScalarSolution F x) {b : ℝ} (hb : F b = 0) (hpos : ∀ y, y < b → 0 < F y)
    (h0 : x 0 < b) : Tendsto x atTop (𝓝 b) := by
  have hin (t : ℝ) (ht : 0 ≤ t) : x t < b := (scalarSolution_side hF hx hb).2 h0 t ht
  have hmono : MonotoneOn x (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hx.continuous
    · rw [interior_Ici]
      exact fun t ht ↦ (hx.inner t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hx.inner t ht).deriv]
      exact (hpos _ (hin t (le_of_lt ht))).le
  let z : ℝ → ℝ := fun t ↦ x (max t 0)
  have hz : Monotone z := fun s t hst ↦ hmono (le_max_right s 0) (le_max_right t 0)
    (max_le_max hst le_rfl)
  have hzb : BddAbove (range z) := ⟨b, by rintro _ ⟨t, rfl⟩; exact (hin _ (le_max_right t 0)).le⟩
  have hzt := tendsto_atTop_ciSup hz hzb
  have hxz : x =ᶠ[atTop] z := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [z, max_eq_left ht]
  have hxt := hzt.congr' hxz.symm
  have hL := scalarSolution_limit hF.continuous hx hxt
  have hLb : (⨆ t, z t) ≤ b := ciSup_le fun t ↦ (hin _ (le_max_right t 0)).le
  rcases hLb.lt_or_eq with hlt | heq
  · exact absurd hL (ne_of_gt (hpos _ hlt))
  · rw [heq] at hxt
    exact hxt


theorem exp_convolution_tendsto {g : ℝ → ℝ} {L : ℝ} (c : ℝ) (hg : ContinuousOn g (Ici 0))
    (hL : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun t ↦ Real.exp (-t) * (c + ∫ s in (0 : ℝ)..t, Real.exp s * g s)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hL (ε / 3) (by positivity)
  set T := max T0 0 with hT
  have hT0' : 0 ≤ T := le_max_right _ _
  have hint (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      IntervalIntegrable (fun s ↦ Real.exp s * (g s - L)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine (Real.continuous_exp.continuousOn).mul (hg.sub continuousOn_const) |>.mono ?_
    intro s hs
    simp only [mem_Ici]
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hs; linarith [hs.1]
    · rw [uIcc_of_ge h] at hs; linarith [hs.1]
  set A := |∫ s in (0 : ℝ)..T, Real.exp s * (g s - L)| with hA
  have hev : Tendsto (fun t ↦ Real.exp (-t) * (|c - L| + A)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (|c - L| + A))
  obtain ⟨T1, hT1⟩ := Metric.tendsto_atTop.mp hev (ε / 3) (by positivity)
  refine ⟨max T T1, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := hT0'.trans htT
  have hexp : ∫ s in (0 : ℝ)..t, Real.exp s * L = (Real.exp t - 1) * L := by
    rw [intervalIntegral.integral_mul_const, integral_exp, Real.exp_zero]
  have hsplit : ∫ s in (0 : ℝ)..t, Real.exp s * g s =
      (Real.exp t - 1) * L + ((∫ s in (0 : ℝ)..T, Real.exp s * (g s - L)) +
        ∫ s in T..t, Real.exp s * (g s - L)) := by
    have hcL : IntervalIntegrable (fun s ↦ Real.exp s * L) volume 0 t :=
      (Real.continuous_exp.mul continuous_const).intervalIntegrable 0 t
    have hadd := intervalIntegral.integral_add hcL (hint 0 t le_rfl ht0)
    have hfun : (fun s ↦ Real.exp s * L + Real.exp s * (g s - L)) = fun s ↦ Real.exp s * g s := by
      funext s; ring
    rw [hfun] at hadd
    rw [hadd, hexp, intervalIntegral.integral_add_adjacent_intervals (hint 0 T le_rfl hT0')
      (hint T t hT0' ht0)]
  have htail : |∫ s in T..t, Real.exp s * (g s - L)| ≤ ε / 3 * Real.exp t := by
    have hb : ∀ s ∈ Ioc T t, ‖Real.exp s * (g s - L)‖ ≤ Real.exp s * (ε / 3) := by
      intro s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s)]
      have := hT0 s ((le_max_left T0 0).trans hs.1.le)
      rw [Real.dist_eq] at this
      exact mul_le_mul_of_nonneg_left this.le (Real.exp_pos s).le
    have hce : IntervalIntegrable (fun s ↦ Real.exp s * (ε / 3)) volume T t :=
      (Real.continuous_exp.mul continuous_const).intervalIntegrable _ _
    have h1 := intervalIntegral.norm_integral_le_of_norm_le htT
      (Eventually.of_forall fun s hs ↦ hb s hs) hce
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_exp] at h1
    have : (Real.exp t - Real.exp T) * (ε / 3) ≤ ε / 3 * Real.exp t := by
      nlinarith [Real.exp_pos T]
    linarith
  have hT1t := hT1 t ((le_max_right _ _).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hT1t
  rw [Real.dist_eq, hsplit]
  have hrw : Real.exp (-t) * (c + ((Real.exp t - 1) * L +
      ((∫ s in (0 : ℝ)..T, Real.exp s * (g s - L)) + ∫ s in T..t, Real.exp s * (g s - L)))) - L =
      Real.exp (-t) * (c - L) + Real.exp (-t) * (∫ s in (0 : ℝ)..T, Real.exp s * (g s - L)) +
        Real.exp (-t) * ∫ s in T..t, Real.exp s * (g s - L) := by
    have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    linear_combination (L) * this
  rw [hrw]
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have h3 : |Real.exp (-t) * ∫ s in T..t, Real.exp s * (g s - L)| ≤ ε / 3 := by
    rw [abs_mul, abs_of_pos he]
    calc Real.exp (-t) * |∫ s in T..t, Real.exp s * (g s - L)|
        ≤ Real.exp (-t) * (ε / 3 * Real.exp t) := mul_le_mul_of_nonneg_left htail he.le
      _ = ε / 3 := by
        rw [mul_comm (ε / 3), ← mul_assoc, ← Real.exp_add]; simp
  have h12 : |Real.exp (-t) * (c - L) + Real.exp (-t) * (∫ s in (0 : ℝ)..T,
      Real.exp s * (g s - L))| ≤ Real.exp (-t) * (|c - L| + A) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos he]
    linarith
  calc _ ≤ |Real.exp (-t) * (c - L) + Real.exp (-t) * (∫ s in (0 : ℝ)..T,
        Real.exp s * (g s - L))| + |Real.exp (-t) * ∫ s in T..t, Real.exp s * (g s - L)| :=
      abs_add_le _ _
    _ < ε := by linarith


end
end MindFormal.A630TwoRaces
