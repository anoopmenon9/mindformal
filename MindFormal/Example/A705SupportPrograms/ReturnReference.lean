import MindFormal.Example.A705SupportPrograms.ReturnPrefix

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! The zero-innovation reference of paragraph 7's deterministic-reply example on its pre-action
window: the smooth branch's local constants, the reference's native first focus, and its
integral equation inside the C² ball through a window `T₀ ≤ 1/100`. -/
namespace MindFormal.A705SupportPrograms.Return
noncomputable section
open Set MeasureTheory Metric ResponsiveSearch
open scoped NNReal BigOperators

/-- The modified entry state, `x_j(0) = .3`. -/
def s0 : Coord → ℝ := (start (3/10)).val

theorem integral_eval {f : ℝ → (Coord → ℝ)} {t : ℝ} (hf : IntervalIntegrable f volume 0 t) (c : Coord) :
    (∫ s in (0 : ℝ)..t, f s) c = ∫ s in (0 : ℝ)..t, f s c :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord ↦ ℝ) c).intervalIntegral_comp_comm hf).symm

/-- The smooth branch's local constants near the entry state. -/
structure LocalData where
  r : ℝ
  L : ℝ
  K : ℝ
  M : ℝ
  T0 : ℝ
  hr : 0 < r
  hr1 : r ≤ 1 / 100
  hL : 0 ≤ L
  hK : 0 ≤ K
  hM : 0 ≤ M
  hT0 : 0 < T0
  hT01 : T0 ≤ 1 / 100
  hMT : M * T0 < r / 2
  cF : ContinuousOn preDrift (closedBall s0 r)
  cD : ContinuousOn (fderiv ℝ preDrift) (closedBall s0 r)
  DL : ∀ y ∈ closedBall s0 r, ‖fderiv ℝ preDrift y‖ ≤ L
  Lip : ∀ y ∈ closedBall s0 r, ∀ z ∈ closedBall s0 r, ‖preDrift z - preDrift y‖ ≤ L * ‖z - y‖
  Tay : ∀ y ∈ closedBall s0 r, ∀ z ∈ closedBall s0 r,
    ‖preDrift z - preDrift y - fderiv ℝ preDrift y (z - y)‖ ≤ K * ‖z - y‖ ^ 2
  FM : ∀ y ∈ closedBall s0 r, ‖preDrift y‖ ≤ M

theorem localData_exists : Nonempty LocalData := by
  obtain ⟨r0, hr0, L, K, hL, hK, hcF, hcD, hDL, hLip, hTay⟩ := local_bounds (F := preDrift) (s0 := s0) preDrift_smooth
  set r := min r0 (1 / 100) with hrdef
  have hr : 0 < r := lt_min hr0 (by norm_num)
  have hsub : closedBall s0 r ⊆ closedBall s0 r0 := closedBall_subset_closedBall (min_le_left _ _)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall s0 r).exists_bound_of_continuousOn (hcF.mono hsub)
  set M := max M0 0
  set T0 := min (1 / 100) (r / (4 * (M + 1)))
  have hM : 0 ≤ M := le_max_right _ _
  have hT0 : 0 < T0 := lt_min (by norm_num) (by positivity)
  have hMT : M * T0 < r / 2 := by
    have h1 : T0 ≤ r / (4 * (M + 1)) := min_le_right _ _
    have h2 : M * T0 ≤ M * (r / (4 * (M + 1))) := mul_le_mul_of_nonneg_left h1 hM
    have h3 : M * (r / (4 * (M + 1))) ≤ r / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  exact ⟨⟨r, L, K, M, T0, hr, min_le_right _ _, hL, hK, hM, hT0, min_le_left _ _, hMT, hcF.mono hsub,
    hcD.mono hsub, fun y hy ↦ hDL y (hsub hy), fun y hy z hz ↦ hLip y (hsub hy) z (hsub hz),
    fun y hy z hz ↦ hTay y (hsub hy) z (hsub hz), fun y hy ↦ (hM0 y hy).trans (le_max_left _ _)⟩⟩

/-- The fixed local constants. -/
def loc : LocalData := Classical.choice localData_exists

theorem s0_activity (i : Fin 3) : mindActivity s0 i = ![1/50, 3/10, 1/10] i := by
  fin_cases i <;> norm_num [s0, start, mindActivity]

/-- States in the C² ball have positive activities. -/
theorem ball_activity_pos {y : Coord → ℝ} (hy : y ∈ closedBall s0 loc.r) (i : Fin 3) : 0 < mindActivity y i := by
  have h1 : |y (.inr (.inl i)) - s0 (.inr (.inl i))| ≤ loc.r := by
    have := norm_le_pi_norm (y - s0) (.inr (.inl i))
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [← Real.norm_eq_abs]; exact this.trans hy
  have h2 := s0_activity i
  change 0 < y (.inr (.inl i))
  change s0 (.inr (.inl i)) = _ at h2
  have hr := loc.hr1
  have hlo : (1 : ℝ) / 50 ≤ s0 (.inr (.inl i)) := by
    rw [h2]; fin_cases i <;> norm_num
  linarith [(abs_le.mp h1).1]

/-- The reference for threshold `a` and timestamp rule `ts`. -/
abbrev refRun (a : ℚ) (ts : ℝ) : PhysicalGlobalData 3 2 Unit Unit :=
  referenceData a (3/10) (discontinuousSelect ts) (discontinuousSelect_measurable ts)

theorem ref_score (a : ℚ) (ts : ℝ) (c : Bool) (t : ℝ) (i : Fin 3) :
    (refRun a ts).reads.scores c ((refRun a ts).realPath t) i =
      mindActivity ((refRun a ts).state t) i +
        (mindValue ((refRun a ts).state t) i 0 () - mindValue ((refRun a ts).state t) i 1 ()) / 100 := by
  cases c
  · exact (score_eq 1 a _).1
  · exact (score_eq 1 a _).2

theorem ref_start (a : ℚ) (ts : ℝ) : (refRun a ts).state 0 = s0 := physicalGlobal_state_zero _

/-- The reference's native initial focus is `j`. -/
theorem ref_first_focus (a : ℚ) (ts : ℝ) (H : ℝ≥0) :
    (((refRun a ts).native H true).search 0).event = some (0, 1) := by
  let R := refRun a ts
  have hx (i : Fin 3) : mindActivity (R.state 0) i = ![1/50, 3/10, 1/10] i := by
    rw [ref_start]; exact s0_activity i
  have hy (i : Fin 3) : R.reads.scores true (R.realPath 0) i = ![1/50, 3/10, 1/10] i - 1/1000 := by
    rw [ref_score, ref_start]
    fin_cases i <;> norm_num [s0, start, mindActivity, mindValue]
  have hg : 0 ≤ R.reads.guards true (R.realPath 0) 1 := by
    change 0 ≤ min (mindActivity (R.state 0) 1 - _) (R.reads.scores true (R.realPath 0) 1 - _)
    rw [hx, hy]
    change 0 ≤ min ((3/10:ℝ) - ((1/5:ℚ):ℝ)) ((3/10:ℝ) - 1/1000 - ((1/4:ℚ):ℝ))
    norm_num
  obtain ⟨t, ht, he⟩ := native_first_certificate ((R.native H true).search 0) 1
    (L := 0) (U := 0) (by rw [(R.native H true).initial_release]) H.coe_nonneg
    (fun s hs hlt _ ↦ by rw [(R.native H true).initial_release] at hs; linarith)
    hg (by
      intro s hs j hj _
      have hz : s = 0 := le_antisymm hs.2 hs.1
      subst s
      refine ⟨hg, ?_⟩
      rw [hy, hy]
      fin_cases j <;> norm_num at *)
  have ht0 : t = 0 := le_antisymm ht.2 ht.1
  subst t
  exact he

theorem ref_pulse (a : ℚ) (ts : ℝ) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) (1 / 5)) : (refRun a ts).pulse t = ![0, 1, 0] := by
  funext i
  have hh := ResponsivePerturbation.first_focus_pulse (refRun a ts) 1 1 (ref_first_focus a ts 1) t
    ⟨ht.1, by norm_num; linarith [ht.2]⟩ (by
      have hp : (refRun a ts).pause true = (1/5 : ℝ) := by
        change (mind 1 a).pause true = (1/5 : ℝ)
        norm_num [mind, RationalMind.toInstance, data]
      rw [hp]; exact ht.2) i
  rw [hh]
  fin_cases i <;> norm_num

/-- The reference's integral equation and ball through the window. -/
theorem ref_window (a : ℚ) (ts : ℝ) :
    ∀ t ∈ Icc 0 loc.T0, (refRun a ts).state t ∈ closedBall s0 (loc.r / 2) ∧
      (refRun a ts).state t = s0 + ∫ s in (0 : ℝ)..t, preDrift ((refRun a ts).state s) := by
  let R := refRun a ts
  have hc : Continuous fun s ↦ R.state s := R.state.continuous
  have hT := loc.hT01
  have heq (t : ℝ) (ht : t ∈ Icc 0 loc.T0) (hpre : ∀ s ∈ Icc 0 t, R.state s ∈ closedBall s0 loc.r) :
      R.state t = s0 + ∫ s in (0 : ℝ)..t, preDrift (R.state s) := by
    have hint : IntervalIntegrable (fun s ↦ preDrift (R.state s)) volume 0 t :=
      (loc.cF.comp hc.continuousOn (fun s hs ↦ hpre s hs)).intervalIntegrable_of_Icc ht.1
    funext c
    rw [Pi.add_apply, integral_eval hint c]
    have h := prefix_eq R 1 a rfl ht.1
      (fun s hs ↦ discontinuous_reference_input_before a ts s ⟨hs.1, by linarith [hs.2, ht.2]⟩)
      (fun s hs ↦ ref_pulse a ts s ⟨hs.1, by linarith [hs.2, ht.2]⟩)
      (fun s hs ↦ ball_activity_pos (hpre s hs)) c
    rw [h, ref_start]
    simp [R, referenceData]
  have hbound (t : ℝ) (ht : t ∈ Icc 0 loc.T0) (hpre : ∀ s ∈ Icc 0 t, R.state s ∈ closedBall s0 loc.r) :
      ‖R.state t - s0‖ ≤ loc.M * t := by
    rw [heq t ht hpre, add_sub_cancel_left]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := loc.M)
      (f := fun s ↦ preDrift (R.state s)) (fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        exact loc.FM _ (hpre s ⟨hs.1.le, hs.2⟩))
    rwa [sub_zero, abs_of_nonneg ht.1] at this
  let T' : ℝ≥0 := ⟨loc.T0, loc.hT0.le⟩
  have hhalf (y : Coord → ℝ) (hy : ‖y - s0‖ ≤ loc.r / 2) : y ∈ closedBall s0 loc.r := by
    rw [mem_closedBall, dist_eq_norm]; linarith [loc.hr]
  have hbar := continuous_prefix_barrier (C := Unit) (T := T') (fun s _ ↦ ‖R.state s - s0‖) (fun _ ↦ loc.r / 2)
    (fun _ ↦ (hc.sub continuous_const).norm.comp NNReal.continuous_coe)
    (fun _ ↦ by
      rw [NNReal.coe_zero, ref_start, sub_self, norm_zero]; linarith [loc.hr])
    (fun t ht hpre s hs _ ↦ by
      have htT : (s : ℝ) ∈ Icc 0 loc.T0 := ⟨s.coe_nonneg, by exact_mod_cast hs.trans ht⟩
      have hpre' : ∀ q ∈ Icc 0 (s : ℝ), R.state q ∈ closedBall s0 loc.r := fun q hq ↦ by
        have := hpre q.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hq.2).trans hs) ()
        rw [Real.coe_toNNReal _ hq.1] at this
        exact hhalf _ this
      have h1 := hbound s htT hpre'
      have h2 : loc.M * s ≤ loc.M * loc.T0 := mul_le_mul_of_nonneg_left htT.2 loc.hM
      have := loc.hMT
      change ‖R.state s - s0‖ < loc.r / 2
      linarith)
  have hall (t : ℝ) (ht : t ∈ Icc 0 loc.T0) : ‖R.state t - s0‖ ≤ loc.r / 2 := by
    have := hbar t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) ()
    rw [Real.coe_toNNReal _ ht.1] at this
    exact this.le
  intro t ht
  refine ⟨by rw [mem_closedBall, dist_eq_norm]; exact hall t ht, heq t ht fun s hs ↦ hhalf _ (hall s ⟨hs.1, hs.2.trans ht.2⟩)⟩

end
end MindFormal.A705SupportPrograms.Return
