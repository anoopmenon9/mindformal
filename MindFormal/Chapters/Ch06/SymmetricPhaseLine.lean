import MindFormal.Tools.ReflectedODE
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
11.14 (SF3)-(SF4): the scalar phase line of the symmetric held comparison. A globally Lipschitz
scalar field has a solution on [0,∞) from every start, glued from the unique finite-horizon
solutions of the reflected solver with no reflected coordinate and no driver; its solutions do not
cross equilibria, and between equilibria they are monotone and converge to the equilibrium the
field's sign points to.
-/

namespace MindFormal
noncomputable section
open Set Filter Topology
open scoped NNReal

/-- 11.14 (SF3): a solution of x'=F(x) on [0,∞): continuous there, with right derivative F(x(t))
at every t≥0 and derivative F(x(t)) at every t>0. -/
structure ScalarSolution (F : ℝ → ℝ) (x : ℝ → ℝ) : Prop where
  continuous : ContinuousOn x (Ici 0)
  right : ∀ t, 0 ≤ t → HasDerivWithinAt x (F (x t)) (Ici t) t
  inner : ∀ t, 0 < t → HasDerivAt x (F (x t)) t

section Engine

variable {F : ℝ → ℝ} {K : ℝ≥0}

/-- The vector field on Fin 1 → ℝ carrying F. -/
def scalarField (F : ℝ → ℝ) : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ F (z 0)

theorem scalarField_lipschitz (hF : LipschitzWith K F) : LipschitzWith K (scalarField F) := by
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  rw [dist_pi_le_iff (by positivity)]
  intro i
  calc dist (scalarField F z i) (scalarField F z' i) = dist (F (z 0)) (F (z' 0)) := rfl
    _ ≤ K * dist (z 0) (z' 0) := hF.dist_le_mul _ _
    _ ≤ K * dist z z' := mul_le_mul_of_nonneg_left (dist_le_pi_dist z z' 0) K.coe_nonneg

/-- The unique horizon-n solution of the unreflected, undriven integral equation. -/
def horizonSolution (hF : LipschitzWith K F) (y0 : ℝ) (n : ℕ) :
    C(HorizonTime ((n : ℝ≥0) : ℝ), Fin 1 → ℝ) :=
  (reflectedODE_global_lipschitz (n : ℝ≥0).coe_nonneg (fun _ ↦ false) (scalarField F)
    (scalarField_lipschitz hF) (fun _ ↦ y0) 0).exists.choose

/-- The horizon-n solution read on the real line. -/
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

/-- The primitive form agreeing with the horizon path on [0,n]. -/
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

/-- Horizons agree where both are defined. -/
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

/-- The glued solution on [0,∞). -/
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

/-- Two solutions from one start agree on [0,∞). -/
theorem scalarSolution_unique (hF : LipschitzWith K F) {x y : ℝ → ℝ}
    (hx : ScalarSolution F x) (hy : ScalarSolution F y) (h0 : x 0 = y 0) :
    ∀ t, 0 ≤ t → x t = y t := by
  intro t ht
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ univ) (K := K)
    (fun _ _ ↦ hF.lipschitzOnWith) (hx.continuous.mono Icc_subset_Ici_self)
    (fun s hs ↦ hx.right s hs.1) (fun _ _ ↦ mem_univ _)
    (hy.continuous.mono Icc_subset_Ici_self) (fun s hs ↦ hy.right s hs.1)
    (fun _ _ ↦ mem_univ _) h0 ⟨ht, le_rfl⟩

/-- A solution starting at an equilibrium stays there. -/
theorem scalarSolution_equilibrium (hF : LipschitzWith K F) {x : ℝ → ℝ} (hx : ScalarSolution F x)
    {e : ℝ} (he : F e = 0) (h0 : x 0 = e) : ∀ t, 0 ≤ t → x t = e := by
  have hc : ScalarSolution F (fun _ ↦ e) :=
    ⟨continuousOn_const, fun t _ ↦ by rw [he]; exact hasDerivWithinAt_const _ _ _,
      fun t _ ↦ by rw [he]; exact hasDerivAt_const _ _⟩
  exact scalarSolution_unique hF hx hc h0

/-- A solution not starting at an equilibrium never reaches it. -/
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

/-- Starting strictly above (below) an equilibrium, a solution stays strictly above (below). -/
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

/-- A convergent solution converges to an equilibrium. -/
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
      have := div_pos (show (0:ℝ) < 3 by norm_num) hc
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
      have := div_pos (show (0:ℝ) < 3 by norm_num) hc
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

/-- Between equilibria a<b with F<0 strictly between, a solution starting between converges
down to a. -/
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

/-- Between equilibria a<b with F>0 strictly between, a solution starting between converges
up to b. -/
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

/-- Above the top equilibrium b with F<0 above it, a solution starting above converges down
to b. -/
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

section Symmetric

/-- 11.14 (SF2): the common clipped target of the symmetric held comparison at total new
activity X: Mr members of raw input I+W·X, external load Hx, gate g. -/
def symTarget (Mr I W Hx g X : ℝ) : ℝ := max ((I + W * X) / (Hx + Mr * (I + W * X)) - g) 0

/-- 11.14 (SF3): the mean drift ν(T(Mr·ȳ)-ȳ), the mean read at its positive part. -/
def symDrift (ν Mr I W Hx g y : ℝ) : ℝ := ν * (symTarget Mr I W Hx g (Mr * max y 0) - y)

theorem symShare_lipschitz {Mr Hx A B : ℝ} (hM : 0 ≤ Mr) (hH : 0 < Hx) (hA : 0 ≤ A)
    (hB : 0 ≤ B) : |A / (Hx + Mr * A) - B / (Hx + Mr * B)| ≤ |A - B| / Hx := by
  have hdA : 0 < Hx + Mr * A := by positivity
  have hdB : 0 < Hx + Mr * B := by positivity
  have he : A / (Hx + Mr * A) - B / (Hx + Mr * B) =
      Hx * (A - B) / ((Hx + Mr * A) * (Hx + Mr * B)) := by
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_pos hH, abs_of_pos (mul_pos hdA hdB), div_le_div_iff₀
    (mul_pos hdA hdB) hH]
  have h1 : 0 ≤ Mr * A := mul_nonneg hM hA
  have h2 : 0 ≤ Mr * B := mul_nonneg hM hB
  have hprod : Hx * Hx ≤ (Hx + Mr * A) * (Hx + Mr * B) := by
    nlinarith [mul_nonneg h1 h2, mul_nonneg hH.le h1, mul_nonneg hH.le h2]
  have hm := mul_le_mul_of_nonneg_left hprod (abs_nonneg (A - B))
  calc Hx * |A - B| * Hx = |A - B| * (Hx * Hx) := by ring
    _ ≤ _ := hm

theorem symDrift_lipschitz {ν Mr I W Hx g : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ Mr) (hI : 0 ≤ I)
    (hW : 0 ≤ W) (hH : 0 < Hx) :
    LipschitzWith (Real.toNNReal (ν * (W * Mr / Hx + 1))) (symDrift ν Mr I W Hx g) := by
  apply LipschitzWith.of_dist_le_mul
  intro y y'
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hA : 0 ≤ I + W * (Mr * max y 0) := by positivity
  have hA' : 0 ≤ I + W * (Mr * max y' 0) := by positivity
  have hs := symShare_lipschitz hM hH hA hA'
  have hmax : |max y 0 - max y' 0| ≤ |y - y'| := abs_max_sub_max_le_abs y y' 0
  have hT : |symTarget Mr I W Hx g (Mr * max y 0) - symTarget Mr I W Hx g (Mr * max y' 0)| ≤
      W * Mr / Hx * |y - y'| := by
    unfold symTarget
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show (I + W * (Mr * max y 0)) / (Hx + Mr * (I + W * (Mr * max y 0))) - g -
      ((I + W * (Mr * max y' 0)) / (Hx + Mr * (I + W * (Mr * max y' 0))) - g) =
      (I + W * (Mr * max y 0)) / (Hx + Mr * (I + W * (Mr * max y 0))) -
      (I + W * (Mr * max y' 0)) / (Hx + Mr * (I + W * (Mr * max y' 0))) by ring]
    refine hs.trans ?_
    rw [show I + W * (Mr * max y 0) - (I + W * (Mr * max y' 0)) =
      W * Mr * (max y 0 - max y' 0) by ring, abs_mul, abs_of_nonneg (mul_nonneg hW hM),
      div_le_iff₀ hH]
    have : W * Mr / Hx * |y - y'| * Hx = W * Mr * |y - y'| := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hmax (mul_nonneg hW hM)
  unfold symDrift
  rw [show ν * (symTarget Mr I W Hx g (Mr * max y 0) - y) -
      ν * (symTarget Mr I W Hx g (Mr * max y' 0) - y') =
      ν * ((symTarget Mr I W Hx g (Mr * max y 0) - symTarget Mr I W Hx g (Mr * max y' 0)) -
        (y - y')) by ring, abs_mul, abs_of_nonneg hν]
  have htri := abs_sub (symTarget Mr I W Hx g (Mr * max y 0) -
    symTarget Mr I W Hx g (Mr * max y' 0)) (y - y')
  nlinarith [mul_le_mul_of_nonneg_left (htri.trans (add_le_add hT le_rfl)) hν]

/-- 11.14 (SF3): for positive mean activity the drift's sign is the opposite of the quadratic
D2y²+D1y+D0's, with D2=Mr²W, D1=Hx+Mr·I-Mr·W(1-Mr·g), D0=g·Hx-(1-Mr·g)I. -/
theorem symDrift_sign {ν Mr I W Hx g y : ℝ} (hν : 0 < ν) (hM : 0 ≤ Mr) (hI : 0 ≤ I) (hW : 0 ≤ W)
    (hH : 0 < Hx) (hy : 0 < y) :
    let q := Mr ^ 2 * W * y ^ 2 + (Hx + Mr * I - Mr * W * (1 - Mr * g)) * y +
      (g * Hx - (1 - Mr * g) * I)
    (0 < symDrift ν Mr I W Hx g y ↔ q < 0) ∧ (symDrift ν Mr I W Hx g y < 0 ↔ 0 < q) ∧
    (symDrift ν Mr I W Hx g y = 0 ↔ q = 0) := by
  intro q
  have hA : 0 ≤ I + W * (Mr * y) := by positivity
  have hd : 0 < Hx + Mr * (I + W * (Mr * y)) := by positivity
  have hpoly : (I + W * (Mr * y)) - (g + y) * (Hx + Mr * (I + W * (Mr * y))) = -q := by
    simp only [q]
    ring
  have hshare : (I + W * (Mr * y)) / (Hx + Mr * (I + W * (Mr * y))) - g - y =
      -q / (Hx + Mr * (I + W * (Mr * y))) := by
    rw [← hpoly]
    field_simp
    ring
  have hmy : max y 0 = y := max_eq_left hy.le
  unfold symDrift symTarget
  rw [hmy]
  set s := (I + W * (Mr * y)) / (Hx + Mr * (I + W * (Mr * y))) - g
  have key : s - y = -q / (Hx + Mr * (I + W * (Mr * y))) := hshare
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left hν, sub_pos, lt_max_iff]
    constructor
    · rintro (h | h)
      · have : 0 < -q / (Hx + Mr * (I + W * (Mr * y))) := by linarith
        have := (div_pos_iff_of_pos_right hd).mp this
        linarith
      · linarith
    · intro h
      left
      have : 0 < -q / (Hx + Mr * (I + W * (Mr * y))) := div_pos (by linarith) hd
      linarith
  · rw [mul_neg_iff, sub_neg, sub_pos]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · have h1 : s < y := lt_of_le_of_lt (le_max_left _ _) h
        have : -q / (Hx + Mr * (I + W * (Mr * y))) < 0 := by linarith
        have := (div_neg_iff.mp this)
        rcases this with ⟨_, h2⟩ | ⟨h2, _⟩
        · linarith
        · linarith
      · linarith
    · intro h
      left
      refine ⟨hν, max_lt ?_ hy⟩
      have : -q / (Hx + Mr * (I + W * (Mr * y))) < 0 := div_neg_of_neg_of_pos (by linarith) hd
      linarith
  · rw [mul_eq_zero, or_iff_right hν.ne', sub_eq_zero]
    constructor
    · intro h
      have hs : s = y := by
        by_contra hne
        rcases le_or_gt s 0 with h0 | h0
        · rw [max_eq_right h0] at h
          linarith
        · rw [max_eq_left h0.le] at h
          exact hne h
      have : -q / (Hx + Mr * (I + W * (Mr * y))) = 0 := by linarith
      rcases div_eq_zero_iff.mp this with h1 | h1
      · linarith
      · linarith
    · intro h
      have : s - y = 0 := by rw [key, h, neg_zero, zero_div]
      rw [max_eq_left (by linarith)]
      linarith

end Symmetric

section Roots

/-- 11.14 (SF3): the linear coefficient D1=Hx+Mr·I-Mr·W(1-Mr·g). -/
def symD1 (Mr I W Hx g : ℝ) : ℝ := Hx + Mr * I - Mr * W * (1 - Mr * g)

/-- 11.14 (SF3): the constant coefficient D0=g·Hx-(1-Mr·g)I. -/
def symD0 (Mr I Hx g : ℝ) : ℝ := g * Hx - (1 - Mr * g) * I

/-- 11.14 (SF3): the separating mean activity x̄₋. -/
def symRootLow (Mr I W Hx g : ℝ) : ℝ :=
  (-symD1 Mr I W Hx g - Real.sqrt (symD1 Mr I W Hx g ^ 2 - 4 * (Mr ^ 2 * W) * symD0 Mr I Hx g)) /
    (2 * (Mr ^ 2 * W))

/-- 11.14 (SF3): the stable high mean activity x̄₊. -/
def symRootHigh (Mr I W Hx g : ℝ) : ℝ :=
  (-symD1 Mr I W Hx g + Real.sqrt (symD1 Mr I W Hx g ^ 2 - 4 * (Mr ^ 2 * W) * symD0 Mr I Hx g)) /
    (2 * (Mr ^ 2 * W))

/-- 11.14 (SF3): under bistability (D0>0, D1<0, D1²>4D2D0) the two roots are positive and
ordered, and the drift has the phase-line signs: zero at 0, x̄₋, x̄₊, negative on (0,x̄₋) and
above x̄₊, positive between. -/
theorem sym_roots {ν Mr I W Hx g : ℝ} (hν : 0 < ν) (hM : 1 ≤ Mr) (hI : 0 ≤ I) (hW : 0 < W)
    (hH : 0 < Hx) (hD0 : 0 < symD0 Mr I Hx g) (hD1 : symD1 Mr I W Hx g < 0)
    (hdisc : 4 * (Mr ^ 2 * W) * symD0 Mr I Hx g < symD1 Mr I W Hx g ^ 2) :
    let xm := symRootLow Mr I W Hx g
    let xp := symRootHigh Mr I W Hx g
    0 < xm ∧ xm < xp ∧ symDrift ν Mr I W Hx g 0 = 0 ∧ symDrift ν Mr I W Hx g xm = 0 ∧
    symDrift ν Mr I W Hx g xp = 0 ∧ (∀ y ∈ Ioo 0 xm, symDrift ν Mr I W Hx g y < 0) ∧
    (∀ y ∈ Ioo xm xp, 0 < symDrift ν Mr I W Hx g y) ∧
    (∀ y, xp < y → symDrift ν Mr I W Hx g y < 0) := by
  intro xm xp
  have hM0 : 0 ≤ Mr := by linarith
  set D1 := symD1 Mr I W Hx g with hD1def
  set D0 := symD0 Mr I Hx g with hD0def
  set D2 := Mr ^ 2 * W with hD2def
  have hD2 : 0 < D2 := by positivity
  set r := Real.sqrt (D1 ^ 2 - 4 * D2 * D0) with hr
  have hr2 : r ^ 2 = D1 ^ 2 - 4 * D2 * D0 := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrlt : r < -D1 := by
    have : r ^ 2 < (-D1) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) this
  have hxm : xm = (-D1 - r) / (2 * D2) := rfl
  have hxp : xp = (-D1 + r) / (2 * D2) := rfl
  have hxm0 : 0 < xm := by rw [hxm]; exact div_pos (by linarith) (by linarith)
  have hxmp : xm < xp := by rw [hxm, hxp]; exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hq (y : ℝ) : D2 * y ^ 2 + D1 * y + D0 = D2 * (y - xm) * (y - xp) := by
    rw [hxm, hxp]
    field_simp
    nlinarith [hr2]
  have sign (y : ℝ) (hy : 0 < y) := symDrift_sign (ν := ν) (g := g) hν hM0 hI hW.le hH hy
  have hq' (y : ℝ) : Mr ^ 2 * W * y ^ 2 + (Hx + Mr * I - Mr * W * (1 - Mr * g)) * y +
      (g * Hx - (1 - Mr * g) * I) = D2 * (y - xm) * (y - xp) := hq y
  refine ⟨hxm0, hxmp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold symDrift symTarget
    rw [max_eq_right le_rfl, mul_zero, mul_zero, add_zero, sub_zero, max_eq_right]
    · ring
    · have hd : 0 < Hx + Mr * I := by positivity
      rw [sub_nonpos, div_le_iff₀ hd]
      have : 0 < g * Hx - (1 - Mr * g) * I := hD0
      nlinarith
  · have h := (sign xm hxm0).2.2
    rw [h, hq' xm]
    ring
  · have h := (sign xp (hxm0.trans hxmp)).2.2
    rw [h, hq' xp]
    ring
  · intro y hy
    have h := (sign y hy.1).2.1
    rw [h, hq' y]
    have := mul_pos (mul_pos hD2 (show 0 < xm - y by linarith [hy.2]))
      (show 0 < xp - y by linarith [hy.2, hxmp])
    nlinarith
  · intro y hy
    have h := (sign y (hxm0.trans hy.1)).1
    rw [h, hq' y]
    have := mul_pos (mul_pos hD2 (show 0 < y - xm by linarith [hy.1]))
      (show 0 < xp - y by linarith [hy.2])
    nlinarith
  · intro y hy
    have h := (sign y (by linarith)).2.1
    rw [h, hq' y]
    have := mul_pos (mul_pos hD2 (show 0 < y - xm by linarith)) (show 0 < y - xp by linarith)
    nlinarith

end Roots

section MeanPhaseLine

/-- 11.14 (SF3): a mean solution starting at or above zero stays at or above zero:
e^{νt}ȳ(t) does not decrease, since the target is nonnegative. -/
theorem symDrift_nonneg {ν Mr I W Hx g : ℝ} (hν : 0 ≤ ν) {y : ℝ → ℝ}
    (hy : ScalarSolution (symDrift ν Mr I W Hx g) y) (h0 : 0 ≤ y 0) : ∀ t, 0 ≤ t → 0 ≤ y t := by
  have he (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (ν * t)) (Real.exp (ν * t) * ν) t := by
    simpa using ((hasDerivAt_id t).const_mul ν).exp
  have hmono : MonotoneOn (fun t ↦ Real.exp (ν * t) * y t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        hy.continuous
    · rw [interior_Ici]
      intro t ht
      exact ((he t).mul (hy.inner t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have hd : HasDerivAt (fun t ↦ Real.exp (ν * t) * y t) (Real.exp (ν * t) * ν * y t +
          Real.exp (ν * t) * symDrift ν Mr I W Hx g (y t)) t := (he t).mul (hy.inner t ht)
      rw [hd.deriv]
      unfold symDrift symTarget
      have hT := le_max_right ((I + W * (Mr * max (y t) 0)) /
        (Hx + Mr * (I + W * (Mr * max (y t) 0))) - g) 0
      have hep := Real.exp_pos (ν * t)
      nlinarith [mul_nonneg (mul_nonneg hep.le hν) hT]
  intro t ht
  have h := hmono (mem_Ici.mpr le_rfl) ht ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos (ν * t))).mp (h0.trans h)

/-- 11.14 (SF3)-(SF4): the scalar phase line of the mean. Under bistability every mean solution
from a nonnegative start converges to zero below x̄₋, stays at x̄₋ from x̄₋, and converges to x̄₊
above x̄₋. -/
theorem sym_phase_line {ν Mr I W Hx g : ℝ} (hν : 0 < ν) (hM : 1 ≤ Mr) (hI : 0 ≤ I) (hW : 0 < W)
    (hH : 0 < Hx) (hD0 : 0 < symD0 Mr I Hx g) (hD1 : symD1 Mr I W Hx g < 0)
    (hdisc : 4 * (Mr ^ 2 * W) * symD0 Mr I Hx g < symD1 Mr I W Hx g ^ 2) {y : ℝ → ℝ}
    (hy : ScalarSolution (symDrift ν Mr I W Hx g) y) (h0 : 0 ≤ y 0) :
    (y 0 < symRootLow Mr I W Hx g → Tendsto y atTop (𝓝 0)) ∧
    (y 0 = symRootLow Mr I W Hx g → ∀ t, 0 ≤ t → y t = symRootLow Mr I W Hx g) ∧
    (symRootLow Mr I W Hx g < y 0 → Tendsto y atTop (𝓝 (symRootHigh Mr I W Hx g))) := by
  have hr := sym_roots hν hM hI hW hH hD0 hD1 hdisc
  obtain ⟨hxm0, hxmp, hf0, hfm, hfp, hneg1, hpos, hneg2⟩ := hr
  have hL := symDrift_lipschitz (g := g) hν.le (by linarith : (0 : ℝ) ≤ Mr) hI hW.le hH
  refine ⟨fun hlt ↦ ?_, fun heq ↦ scalarSolution_equilibrium hL hy hfm heq, fun hgt ↦ ?_⟩
  · rcases h0.lt_or_eq with hpos0 | hzero
    · exact scalarSolution_to_lower hL hy hf0 hfm hneg1 ⟨hpos0, hlt⟩
    · have hc := scalarSolution_equilibrium hL hy hf0 hzero.symm
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hc t ht).symm
  · rcases lt_trichotomy (y 0) (symRootHigh Mr I W Hx g) with h1 | h1 | h1
    · exact scalarSolution_to_upper hL hy hfm hfp hpos ⟨hgt, h1⟩
    · have hc := scalarSolution_equilibrium hL hy hfp h1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hc t ht).symm
    · exact scalarSolution_from_above hL hy hfp hneg2 h1

end MeanPhaseLine

section System

/-- 11.14 (SF3): a solution on [0,∞) of the symmetric held comparison x_j'=ν(T(Σx)-x_j), with
right derivatives at every t≥0 and derivatives at every t>0. -/
structure SymSystemSolution (ν I W Hx g : ℝ) {M : ℕ} (x : Fin M → ℝ → ℝ) : Prop where
  continuous : ∀ j, ContinuousOn (x j) (Ici 0)
  right : ∀ j t, 0 ≤ t → HasDerivWithinAt (x j)
    (ν * (symTarget M I W Hx g (∑ k, x k t) - x j t)) (Ici t) t
  inner : ∀ j t, 0 < t → HasDerivAt (x j) (ν * (symTarget M I W Hx g (∑ k, x k t) - x j t)) t

/-- 11.14 (SF4): the sparse launch: the seeds S at need, every other member at zero. -/
def sparseLaunch {M : ℕ} (S : Finset (Fin M)) (need : ℝ) : Fin M → ℝ :=
  fun j ↦ if j ∈ S then need else 0

theorem symTarget_nonneg (Mr I W Hx g X : ℝ) : 0 ≤ symTarget Mr I W Hx g X := le_max_right _ _

/-- Members starting at or above zero stay at or above zero. -/
theorem sym_system_nonneg {ν I W Hx g : ℝ} (hν : 0 ≤ ν) {M : ℕ} {x : Fin M → ℝ → ℝ}
    (hx : SymSystemSolution ν I W Hx g x) (h0 : ∀ j, 0 ≤ x j 0) :
    ∀ j t, 0 ≤ t → 0 ≤ x j t := by
  intro j
  have he (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (ν * t)) (Real.exp (ν * t) * ν) t := by
    simpa using ((hasDerivAt_id t).const_mul ν).exp
  have hmono : MonotoneOn (fun t ↦ Real.exp (ν * t) * x j t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hx.continuous j)
    · rw [interior_Ici]
      intro t ht
      exact ((he t).mul (hx.inner j t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have hd : HasDerivAt (fun t ↦ Real.exp (ν * t) * x j t) (Real.exp (ν * t) * ν * x j t +
          Real.exp (ν * t) * (ν * (symTarget M I W Hx g (∑ k, x k t) - x j t))) t :=
        (he t).mul (hx.inner j t ht)
      rw [hd.deriv]
      have hT := symTarget_nonneg (M : ℝ) I W Hx g (∑ k, x k t)
      have hep := Real.exp_pos (ν * t)
      nlinarith [mul_nonneg (mul_nonneg hep.le hν) hT]
  intro t ht
  have h := hmono (mem_Ici.mpr le_rfl) ht ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos (ν * t))).mp ((h0 j).trans h)

/-- The members' mean solves the scalar mean equation. -/
theorem sym_system_mean {ν I W Hx g : ℝ} (hν : 0 ≤ ν) {M : ℕ} (hM : 0 < M)
    {x : Fin M → ℝ → ℝ} (hx : SymSystemSolution ν I W Hx g x) (h0 : ∀ j, 0 ≤ x j 0) :
    ScalarSolution (symDrift ν M I W Hx g) (fun t ↦ (∑ k, x k t) / M) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hnn := sym_system_nonneg hν hx h0
  have hval (t : ℝ) (ht : 0 ≤ t) : (∑ j, ν * (symTarget M I W Hx g (∑ k, x k t) - x j t)) / M =
      symDrift ν M I W Hx g ((∑ k, x k t) / M) := by
    have hmean : 0 ≤ (∑ k, x k t) / M := div_nonneg (Finset.sum_nonneg fun k _ ↦ hnn k t ht) hMr.le
    unfold symDrift
    rw [max_eq_left hmean, mul_div_cancel₀ _ hMr.ne', ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (continuousOn_finsetSum _ fun k _ ↦ hx.continuous k).div_const _
  · have h := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ hx.right k t ht).div_const
      (M : ℝ)
    rw [hval t ht] at h
    exact h
  · have h := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hx.inner k t ht).div_const (M : ℝ)
    rw [hval t ht.le] at h
    exact h

/-- Each member differs from the mean by its entering difference decayed at rate ν. -/
theorem sym_system_difference {ν I W Hx g : ℝ} (hν : 0 ≤ ν) {M : ℕ} (hM : 0 < M)
    {x : Fin M → ℝ → ℝ} (hx : SymSystemSolution ν I W Hx g x) (j : Fin M) :
    ∀ t, 0 ≤ t → x j t - (∑ k, x k t) / M =
      (x j 0 - (∑ k, x k 0) / M) * Real.exp (-ν * t) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hL : LipschitzWith (Real.toNNReal ν) (fun z : ℝ ↦ -ν * z) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hν, show -ν * a - -ν * b = -ν * (a - b) by
      ring, abs_mul, abs_neg, abs_of_nonneg hν]
  have hrate (t : ℝ) : ν * (symTarget M I W Hx g (∑ k, x k t) - x j t) -
      (∑ i, ν * (symTarget M I W Hx g (∑ k, x k t) - x i t)) / M =
      -ν * (x j t - (∑ k, x k t) / M) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hd : ScalarSolution (fun z ↦ -ν * z) (fun t ↦ x j t - (∑ k, x k t) / M) := by
    refine ⟨(hx.continuous j).sub ((continuousOn_finsetSum _ fun k _ ↦ hx.continuous k).div_const
      _), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h := (hx.right j t ht).sub ((HasDerivWithinAt.fun_sum (u := Finset.univ)
        fun k _ ↦ hx.right k t ht).div_const (M : ℝ))
      rw [hrate] at h
      exact h
    · have h := (hx.inner j t ht).sub ((HasDerivAt.fun_sum (u := Finset.univ)
        fun k _ ↦ hx.inner k t ht).div_const (M : ℝ))
      rw [hrate] at h
      exact h
  have he : ScalarSolution (fun z ↦ -ν * z)
      (fun t ↦ (x j 0 - (∑ k, x k 0) / M) * Real.exp (-ν * t)) := by
    have hde (t : ℝ) : HasDerivAt (fun t ↦ (x j 0 - (∑ k, x k 0) / M) * Real.exp (-ν * t))
        (-ν * ((x j 0 - (∑ k, x k 0) / M) * Real.exp (-ν * t))) t := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -ν * t) (-ν) t := by
        simpa using (hasDerivAt_id t).const_mul (-ν)
      have := (h1.exp).const_mul (x j 0 - (∑ k, x k 0) / M)
      convert this using 1
      ring
    exact ⟨(Continuous.continuousOn (by fun_prop)), fun t _ ↦ (hde t).hasDerivWithinAt,
      fun t _ ↦ hde t⟩
  exact scalarSolution_unique hL hd he (by simp)

/-- Every nonnegative start has a solution: the mean's global solution plus the decaying
entering differences. -/
theorem sym_system_exists {ν I W Hx g : ℝ} (hν : 0 ≤ ν) {M : ℕ} (hM : 0 < M) (hI : 0 ≤ I)
    (hW : 0 ≤ W) (hH : 0 < Hx) (x0 : Fin M → ℝ) (h0 : ∀ j, 0 ≤ x0 j) :
    ∃ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x ∧ (∀ j, x j 0 = x0 j) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hL := symDrift_lipschitz (g := g) hν hMr.le hI hW hH
  set y0 := (∑ k, x0 k) / M
  obtain ⟨hy, hy0⟩ := globalPath_solution hL y0
  set y := globalPath hL y0
  have hy0' : 0 ≤ y0 := div_nonneg (Finset.sum_nonneg fun k _ ↦ h0 k) hMr.le
  have hynn := symDrift_nonneg hν hy (by rw [hy0]; exact hy0')
  let x : Fin M → ℝ → ℝ := fun j t ↦ y t + (x0 j - y0) * Real.exp (-ν * t)
  have hsum (t : ℝ) : ∑ k, x k t = M * y t := by
    simp only [x, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [y0]
    field_simp
    ring
  have hde (j : Fin M) (t : ℝ) : HasDerivAt (fun t ↦ (x0 j - y0) * Real.exp (-ν * t))
      (-ν * ((x0 j - y0) * Real.exp (-ν * t))) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -ν * t) (-ν) t := by
      simpa using (hasDerivAt_id t).const_mul (-ν)
    have := (h1.exp).const_mul (x0 j - y0)
    convert this using 1
    ring
  have hrate (j : Fin M) (t : ℝ) (ht : 0 ≤ t) : symDrift ν M I W Hx g (y t) +
      -ν * ((x0 j - y0) * Real.exp (-ν * t)) =
      ν * (symTarget M I W Hx g (∑ k, x k t) - x j t) := by
    rw [hsum]
    unfold symDrift
    rw [max_eq_left (hynn t ht)]
    simp only [x]
    ring
  refine ⟨x, ⟨fun j ↦ ?_, fun j t ht ↦ ?_, fun j t ht ↦ ?_⟩, fun j ↦ ?_⟩
  · exact hy.continuous.add (Continuous.continuousOn (by fun_prop))
  · have h := (hy.right t ht).add (hde j t).hasDerivWithinAt
    rw [hrate j t ht] at h
    exact h
  · have h := (hy.inner t ht).add (hde j t)
    rw [hrate j t ht.le] at h
    exact h
  · simp only [x, hy0, mul_zero, Real.exp_zero, mul_one]
    ring

end System

section Launch

attribute [local instance] Classical.propDecidable

theorem sparseLaunch_sum {M : ℕ} (S : Finset (Fin M)) (need : ℝ) :
    ∑ j, sparseLaunch S need j = S.card * need := by
  unfold sparseLaunch
  rw [Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul]

theorem sparseLaunch_nonneg {M : ℕ} (S : Finset (Fin M)) {need : ℝ} (hn : 0 ≤ need) (j : Fin M) :
    0 ≤ sparseLaunch S need j := by
  unfold sparseLaunch
  split_ifs <;> linarith

/-- The members of any solution converge to the mean's limit. -/
theorem sym_members_limit {ν I W Hx g : ℝ} (hν : 0 < ν) {M : ℕ} (hM : 0 < M)
    {x : Fin M → ℝ → ℝ} (hx : SymSystemSolution ν I W Hx g x) {L : ℝ}
    (hmean : Tendsto (fun t ↦ (∑ k, x k t) / M) atTop (𝓝 L)) (j : Fin M) :
    Tendsto (x j) atTop (𝓝 L) := by
  have hdiff := sym_system_difference hν.le hM hx j
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-ν * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have h := hmean.add (hexp.const_mul (x j 0 - (∑ k, x k 0) / M))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have := hdiff t ht
  linarith

/-- 11.14 (SF4): the exact launch characterization. In SF3's bistable comparison with
1≤m*≤M, SF4's root inequalities hold exactly when every positive subcritical sparse launch has
every member converging to zero and every launch of at least m* seeds has every member eventually
above need; every launch has a solution. -/
theorem sym_launch_characterization {ν I W Hx g need : ℝ} {M mstar : ℕ} (hν : 0 < ν)
    (hM : 1 ≤ M) (hI : 0 ≤ I) (hW : 0 < W) (hH : 0 < Hx) (hn : 0 < need)
    (hD0 : 0 < symD0 M I Hx g) (hD1 : symD1 M I W Hx g < 0)
    (hdisc : 4 * ((M : ℝ) ^ 2 * W) * symD0 M I Hx g < symD1 M I W Hx g ^ 2)
    (hm1 : 1 ≤ mstar) (hmM : mstar ≤ M) :
    (∀ S : Finset (Fin M), ∃ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x ∧
      ∀ j, x j 0 = sparseLaunch S need j) ∧
    ((((mstar : ℝ) - 1) * need / M < symRootLow M I W Hx g ∧
      symRootLow M I W Hx g < mstar * need / M ∧ need < symRootHigh M I W Hx g) ↔
    ((∀ m : ℕ, 1 ≤ m → m < mstar → ∀ S : Finset (Fin M), S.card = m →
        ∀ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x →
          (∀ j, x j 0 = sparseLaunch S need j) → ∀ j, Tendsto (x j) atTop (𝓝 0)) ∧
     (∀ m : ℕ, mstar ≤ m → m ≤ M → ∀ S : Finset (Fin M), S.card = m →
        ∀ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x →
          (∀ j, x j 0 = sparseLaunch S need j) → ∃ T, ∀ t, T ≤ t → ∀ j, need < x j t))) := by
  have hM0 : 0 < M := hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMr0 : (0 : ℝ) < M := by linarith
  obtain ⟨hxm0, hxmp, -, -, -, -, -, -⟩ := sym_roots hν hMr hI hW hH hD0 hD1 hdisc
  have exists_sol (S : Finset (Fin M)) : ∃ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x ∧
      ∀ j, x j 0 = sparseLaunch S need j :=
    sym_system_exists hν.le hM0 hI hW.le hH _ (sparseLaunch_nonneg S hn.le)
  -- the mean of a launch and its phase line
  have mean_facts (S : Finset (Fin M)) (x : Fin M → ℝ → ℝ) (hx : SymSystemSolution ν I W Hx g x)
      (hs : ∀ j, x j 0 = sparseLaunch S need j) :
      ScalarSolution (symDrift ν M I W Hx g) (fun t ↦ (∑ k, x k t) / M) ∧
      (∑ k, x k 0) / M = S.card * need / M := by
    have h0 : ∀ j, 0 ≤ x j 0 := fun j ↦ (hs j).symm ▸ sparseLaunch_nonneg S hn.le j
    refine ⟨sym_system_mean hν.le hM0 hx h0, ?_⟩
    rw [Finset.sum_congr rfl (fun k _ ↦ hs k), sparseLaunch_sum]
  have phase (S : Finset (Fin M)) (x : Fin M → ℝ → ℝ) (hx : SymSystemSolution ν I W Hx g x)
      (hs : ∀ j, x j 0 = sparseLaunch S need j) :=
    sym_phase_line hν hMr hI hW hH hD0 hD1 hdisc (mean_facts S x hx hs).1
      (by rw [(mean_facts S x hx hs).2]; positivity)
  have j0 : Fin M := ⟨0, hM0⟩
  -- a mean above need after T if all members are
  have mean_above (x : Fin M → ℝ → ℝ) (t : ℝ) (h : ∀ j, need < x j t) :
      need < (∑ k, x k t) / M := by
    rw [lt_div_iff₀ hMr0]
    have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨j0⟩)
      (fun j (_ : j ∈ Finset.univ) ↦ h j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  refine ⟨exists_sol, ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2, h3⟩
    constructor
    · intro m hm hmlt S hS x hx hs j
      have hy0 : (∑ k, x k 0) / M < symRootLow M I W Hx g := by
        rw [(mean_facts S x hx hs).2, hS]
        have : (m : ℝ) ≤ mstar - 1 := by
          have : m + 1 ≤ mstar := hmlt
          have : ((m + 1 : ℕ) : ℝ) ≤ mstar := by exact_mod_cast this
          push_cast at this
          linarith
        calc (m : ℝ) * need / M ≤ (mstar - 1) * need / M := by
              apply div_le_div_of_nonneg_right _ hMr0.le
              exact mul_le_mul_of_nonneg_right this hn.le
          _ < symRootLow M I W Hx g := h1
      exact sym_members_limit hν hM0 hx ((phase S x hx hs).1 hy0) j
    · intro m hmge hmle S hS x hx hs
      have hy0 : symRootLow M I W Hx g < (∑ k, x k 0) / M := by
        rw [(mean_facts S x hx hs).2, hS]
        calc symRootLow M I W Hx g < mstar * need / M := h2
          _ ≤ m * need / M := by
              apply div_le_div_of_nonneg_right _ hMr0.le
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmge) hn.le
      have hlim := fun j ↦ sym_members_limit hν hM0 hx ((phase S x hx hs).2.2 hy0) j
      have hev : ∀ᶠ t in atTop, ∀ j, need < x j t :=
        eventually_all.mpr fun j ↦ (hlim j).eventually (lt_mem_nhds h3)
      obtain ⟨T, hT⟩ := eventually_atTop.mp hev
      exact ⟨T, hT⟩
  · rintro ⟨hret, hrec⟩
    -- the launch of size m for every m ≤ M
    have launch (m : ℕ) (hm : m ≤ M) : ∃ S : Finset (Fin M), S.card = m := by
      obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin M)))
        (n := m) (by simpa using hm)
      exact ⟨S, hS⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      rcases Nat.lt_or_ge mstar 2 with hlt | hge
      · have : mstar = 1 := by omega
        rw [this] at hcon
        simp at hcon
        linarith
      · obtain ⟨S, hS⟩ := launch (mstar - 1) (by omega)
        obtain ⟨x, hx, hs⟩ := exists_sol S
        have h0 := hret (mstar - 1) (by omega) (by omega) S hS x hx hs j0
        have hy0 : symRootLow M I W Hx g ≤ (∑ k, x k 0) / M := by
          rw [(mean_facts S x hx hs).2, hS]
          have : ((mstar - 1 : ℕ) : ℝ) = (mstar : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]
            simp
          rw [this]
          exact hcon
        rcases hy0.lt_or_eq with hgt | heq
        · have hl := sym_members_limit hν hM0 hx ((phase S x hx hs).2.2 hgt) j0
          have := tendsto_nhds_unique h0 hl
          linarith
        · have hc := (phase S x hx hs).2.1 heq.symm
          have hl : Tendsto (fun t ↦ (∑ k, x k t) / M) atTop (𝓝 (symRootLow M I W Hx g)) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop 0] with t ht
            exact (hc t ht).symm
          have := tendsto_nhds_unique h0 (sym_members_limit hν hM0 hx hl j0)
          linarith
    · by_contra hcon
      push Not at hcon
      obtain ⟨S, hS⟩ := launch mstar hmM
      obtain ⟨x, hx, hs⟩ := exists_sol S
      obtain ⟨T, hT⟩ := hrec mstar le_rfl hmM S hS x hx hs
      have hy0eq : (∑ k, x k 0) / M = mstar * need / M := by rw [(mean_facts S x hx hs).2, hS]
      have hle : (mstar : ℝ) * need / M ≤ need := by
        rw [div_le_iff₀ hMr0]
        have : (mstar : ℝ) ≤ M := by exact_mod_cast hmM
        nlinarith
      rcases (show (∑ k, x k 0) / M ≤ symRootLow M I W Hx g by
          rw [hy0eq]; exact hcon).lt_or_eq with hlt | heq
      · have hl := (phase S x hx hs).1 hlt
        have hev : ∀ᶠ t in atTop, need < (∑ k, x k t) / M := by
          filter_upwards [eventually_ge_atTop T] with t ht
          exact mean_above x t (hT t ht)
        have := ge_of_tendsto hl (hev.mono fun t h ↦ h.le)
        linarith
      · have hc : (∑ k, x k (max T 0)) / M = symRootLow M I W Hx g :=
          (phase S x hx hs).2.1 heq (max T 0) (le_max_right T 0)
        have := mean_above x (max T 0) (hT _ (le_max_left T 0))
        linarith
    · by_contra hcon
      push Not at hcon
      obtain ⟨S, hS⟩ := launch M le_rfl
      obtain ⟨x, hx, hs⟩ := exists_sol S
      obtain ⟨T, hT⟩ := hrec M hmM le_rfl S hS x hx hs
      have hy0eq : (∑ k, x k 0) / M = need := by
        rw [(mean_facts S x hx hs).2, hS]
        field_simp
      have hev : ∀ᶠ t in atTop, need < (∑ k, x k t) / M := by
        filter_upwards [eventually_ge_atTop T] with t ht
        exact mean_above x t (hT t ht)
      rcases lt_trichotomy ((∑ k, x k 0) / M) (symRootLow M I W Hx g) with hlt | heq | hgt
      · have := ge_of_tendsto ((phase S x hx hs).1 hlt) (hev.mono fun t h ↦ h.le)
        linarith
      · have hc : (∑ k, x k (max T 0)) / M = symRootLow M I W Hx g :=
          (phase S x hx hs).2.1 heq (max T 0) (le_max_right T 0)
        have := mean_above x (max T 0) (hT _ (le_max_left T 0))
        linarith
      · have hl := (phase S x hx hs).2.2 hgt
        have hge := ge_of_tendsto hl (hev.mono fun t h ↦ h.le)
        have hxpeq : symRootHigh M I W Hx g = need := le_antisymm hcon hge
        have hfp := (sym_roots hν hMr hI hW hH hD0 hD1 hdisc).2.2.2.2.1
        have hc := scalarSolution_equilibrium
          (symDrift_lipschitz (g := g) hν.le hMr0.le hI hW.le hH)
          (mean_facts S x hx hs).1 hfp (by rw [hy0eq, hxpeq])
        have hc' : (∑ k, x k (max T 0)) / M = symRootHigh M I W Hx g :=
          hc (max T 0) (le_max_right T 0)
        have := mean_above x (max T 0) (hT _ (le_max_left T 0))
        linarith

end Launch

end
end MindFormal
