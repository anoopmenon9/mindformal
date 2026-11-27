import MindFormal.Example.A705SupportPrograms.ReturnReference

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! The reference's transverse first action: on the window every reference (any threshold, any
timestamp rule) follows one path; its `V` score `O_j = x_j + (v_{j,1} - v_{j,2})/100` starts at
`.299` and rises at slope above `.1`, so a rational threshold just above `.299` is crossed once,
transversally, at some `t* < .01`, which is the reference's first native act. -/
namespace MindFormal.A705SupportPrograms.Return
noncomputable section
open Set MeasureTheory Metric ResponsiveSearch Filter Topology
open scoped NNReal BigOperators

/-- Every reference follows the same path through the window. -/
theorem unique_window (a a' : ℚ) (ts ts' : ℝ) :
    ∀ t ∈ Icc 0 loc.T0, (refRun a ts).state t = (refRun a' ts').state t := by
  have h1 := ref_window a ts
  have h2 := ref_window a' ts'
  have hc : Continuous fun s ↦ (refRun a ts).state s - (refRun a' ts').state s :=
    (refRun a ts).state.continuous.sub (refRun a' ts').state.continuous
  have hin (y : Coord → ℝ) (hy : y ∈ closedBall s0 (loc.r / 2)) : y ∈ closedBall s0 loc.r :=
    closedBall_subset_closedBall (by linarith [loc.hr]) hy
  have hg := pathwise_integral_gronwall (H := loc.T0) (A := 0) (K := loc.L) le_rfl loc.hL
    (fun s ↦ ‖(refRun a ts).state s - (refRun a' ts').state s‖) hc.norm (fun _ _ ↦ norm_nonneg _)
    (fun t ht ↦ by
      have e1 := (h1 t ht).2; have e2 := (h2 t ht).2
      have hint1 : IntervalIntegrable (fun s ↦ preDrift ((refRun a ts).state s)) volume 0 t :=
        (loc.cF.comp (refRun a ts).state.continuous.continuousOn
          (fun s hs ↦ hin _ (h1 s ⟨hs.1, hs.2.trans ht.2⟩).1)).intervalIntegrable_of_Icc ht.1
      have hint2 : IntervalIntegrable (fun s ↦ preDrift ((refRun a' ts').state s)) volume 0 t :=
        (loc.cF.comp (refRun a' ts').state.continuous.continuousOn
          (fun s hs ↦ hin _ (h2 s ⟨hs.1, hs.2.trans ht.2⟩).1)).intervalIntegrable_of_Icc ht.1
      have hd : (refRun a ts).state t - (refRun a' ts').state t =
          ∫ s in (0 : ℝ)..t, (preDrift ((refRun a ts).state s) - preDrift ((refRun a' ts').state s)) := by
        rw [intervalIntegral.integral_sub hint1 hint2]
        conv_lhs => rw [e1, e2]
        abel
      rw [hd, zero_add]
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on ht.1
      · exact ((hint1.sub hint2).norm)
      · exact (continuous_const.mul hc.norm).intervalIntegrable _ _
      · intro s hs
        exact loc.Lip _ (hin _ (h2 s ⟨hs.1, hs.2.trans ht.2⟩).1) _ (hin _ (h1 s ⟨hs.1, hs.2.trans ht.2⟩).1))
  intro t ht
  have := hg t ht
  rw [zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- The canonical reference path on the window. -/
def ybar (t : ℝ) : Coord → ℝ := (refRun (1/4) 0).state t

theorem ybar_continuous : Continuous ybar := (refRun (1/4) 0).state.continuous

/-- `V`'s score on `j` as a continuous linear functional of the state. -/
def scoreL : (Coord → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord ↦ ℝ) (.inr (.inl 1)) +
    (1 / 100 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord ↦ ℝ) (.inr (.inr (.inl (1, 0, ())))) -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord ↦ ℝ) (.inr (.inr (.inl (1, 1, ())))))

theorem scoreL_apply (s : Coord → ℝ) :
    scoreL s = mindActivity s 1 + (mindValue s 1 0 () - mindValue s 1 1 ()) / 100 := by
  simp [scoreL, mindActivity, mindValue]; ring

/-- The reference score along the window. -/
def Obar (t : ℝ) : ℝ := scoreL (ybar t)

/-- Its rate. -/
def gbar (u : ℝ) : ℝ := scoreL (preDrift (ybar u))

theorem ybar_ball (t : ℝ) (ht : t ∈ Icc 0 loc.T0) : ybar t ∈ closedBall s0 (loc.r / 2) := (ref_window _ _ t ht).1

theorem ybar_ball' (t : ℝ) (ht : t ∈ Icc 0 loc.T0) : ybar t ∈ closedBall s0 loc.r :=
  closedBall_subset_closedBall (by linarith [loc.hr]) (ybar_ball t ht)

theorem gbar_continuousOn : ContinuousOn gbar (Icc 0 loc.T0) :=
  scoreL.continuous.comp_continuousOn (loc.cF.comp ybar_continuous.continuousOn (fun t ht ↦ ybar_ball' t ht))

theorem Obar_eq (t : ℝ) (ht : t ∈ Icc 0 loc.T0) : Obar t = 299 / 1000 + ∫ u in (0 : ℝ)..t, gbar u := by
  have hint : IntervalIntegrable (fun s ↦ preDrift (ybar s)) volume 0 t :=
    (loc.cF.comp ybar_continuous.continuousOn
      (fun s hs ↦ ybar_ball' s ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_of_Icc ht.1
  unfold Obar gbar
  rw [show ybar t = s0 + ∫ s in (0 : ℝ)..t, preDrift (ybar s) from (ref_window _ _ t ht).2, map_add,
    scoreL.intervalIntegral_comp_comm hint, scoreL_apply]
  norm_num [s0, start, mindActivity, mindValue]

/-- The entry slope exceeds `.15`. -/
theorem gbar_zero : 15 / 100 < gbar 0 := by
  have h := discontinuous_entry_slope 1 (1/4)
  have he : assembledDrift (mind 1 (1/4)).drift (presentation 0) ![0,1,0] (start (3/10)).val = preDrift s0 :=
    preDrift_eq 1 (1/4) _ (start (3/10)).property
  rw [he] at h
  unfold gbar
  rw [show ybar 0 = s0 from ref_start _ _, scoreL_apply]
  exact h.2

theorem Obar_continuousOn : ContinuousOn Obar (Icc 0 loc.T0) :=
  scoreL.continuous.comp_continuousOn ybar_continuous.continuousOn

theorem Obar_zero : Obar 0 = 299 / 1000 := by
  rw [Obar_eq 0 ⟨le_rfl, loc.hT0.le⟩]; simp

/-- The chosen threshold and its transverse reference crossing. -/
structure Cross where
  δ : ℝ
  a : ℚ
  tstar : ℝ
  hδ : 0 < δ
  hδT : δ ≤ loc.T0
  ha1 : (299 / 1000 : ℝ) < a
  ha2 : (a : ℝ) < 3 / 10
  ht0 : 0 < tstar
  htδ : tstar < δ
  hcross : Obar tstar = a
  hbefore : ∀ t ∈ Ico 0 tstar, Obar t < a
  hafter : ∀ t ∈ Ioc tstar δ, (a : ℝ) < Obar t
  hslope : ∀ u ∈ Icc 0 δ, 1 / 10 < gbar u
  hmono : ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ, s ≤ t → (t - s) / 10 ≤ Obar t - Obar s

theorem cross_exists : Nonempty Cross := by
  have hT := loc.hT0
  have hc := gbar_continuousOn 0 ⟨le_rfl, hT.le⟩
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.continuousWithinAt_iff.mp hc (gbar 0 - 1 / 10) (by linarith [gbar_zero])
  set δ := min (δ1 / 2) loc.T0 with hδdef
  have hδ : 0 < δ := lt_min (by positivity) hT
  have hδT : δ ≤ loc.T0 := min_le_right _ _
  have hslope : ∀ u ∈ Icc 0 δ, 1 / 10 < gbar u := by
    intro u hu
    have hd : dist u 0 < δ1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      linarith [hu.2, min_le_left (δ1 / 2) loc.T0]
    have := hδ1' ⟨hu.1, hu.2.trans hδT⟩ hd
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1]
  have hint (s t : ℝ) (hs : s ∈ Icc 0 loc.T0) (ht : t ∈ Icc 0 loc.T0) : IntervalIntegrable gbar volume s t :=
    (gbar_continuousOn.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have hmono : ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ, s ≤ t → (t - s) / 10 ≤ Obar t - Obar s := by
    intro s hs t ht hst
    have hs' : s ∈ Icc 0 loc.T0 := ⟨hs.1, hs.2.trans hδT⟩
    have ht' : t ∈ Icc 0 loc.T0 := ⟨ht.1, ht.2.trans hδT⟩
    rw [Obar_eq t ht', Obar_eq s hs', add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hint 0 t ⟨le_rfl, hT.le⟩ ht') (hint 0 s ⟨le_rfl, hT.le⟩ hs')]
    have := intervalIntegral.integral_mono_on hst (intervalIntegrable_const (c := (1:ℝ) / 10)) (hint s t hs' ht')
      (fun u hu ↦ (hslope u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩).le)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hδ0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hδδ : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  have hObδ : 299 / 1000 + δ / 10 ≤ Obar δ := by
    have := hmono 0 hδ0 δ hδδ hδ.le; rw [Obar_zero] at this; linarith
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show (299 / 1000 : ℝ) < min (299 / 1000 + δ / 10) (3 / 10) from
    lt_min (by linarith) (by norm_num))
  have haδ : (a : ℝ) < Obar δ := lt_of_lt_of_le (lt_of_lt_of_le ha2 (min_le_left _ _)) hObδ
  obtain ⟨tstar, ht, hcross⟩ := intermediate_value_Ioo hδ.le (Obar_continuousOn.mono (Icc_subset_Icc le_rfl hδT))
    (show (a : ℝ) ∈ Ioo (Obar 0) (Obar δ) from ⟨by rw [Obar_zero]; exact ha1, haδ⟩)
  refine ⟨⟨δ, a, tstar, hδ, hδT, ha1, lt_of_lt_of_le ha2 (min_le_right _ _), ht.1, ht.2, hcross,
    fun t htt ↦ ?_, fun t htt ↦ ?_, hslope, hmono⟩⟩
  · have := hmono t ⟨htt.1, (htt.2.trans ht.2).le⟩ tstar ⟨ht.1.le, ht.2.le⟩ htt.2.le
    linarith [htt.2]
  · have := hmono tstar ⟨ht.1.le, ht.2.le⟩ t ⟨(ht.1.trans htt.1).le, htt.2⟩ htt.1.le
    linarith [htt.1]

/-- The fixed threshold and crossing. -/
def C : Cross := Classical.choice cross_exists

theorem tstar_lt : C.tstar < 1 / 100 := lt_of_lt_of_le C.htδ (C.hδT.trans loc.hT01)

theorem Obar_hasDeriv : HasDerivAt Obar (gbar C.tstar) C.tstar := by
  have hT := loc.hT0
  have hin : C.tstar ∈ Ioo 0 loc.T0 := ⟨C.ht0, lt_of_lt_of_le C.htδ C.hδT⟩
  have hint : IntervalIntegrable gbar volume 0 C.tstar :=
    (gbar_continuousOn.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ⟨hin.1.le, hin.2.le⟩)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter gbar (𝓝 C.tstar) :=
    (gbar_continuousOn.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo C.tstar hin
  have hcont : ContinuousAt gbar C.tstar :=
    gbar_continuousOn.continuousAt (Icc_mem_nhds hin.1 hin.2)
  have hd := (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).const_add (299 / 1000 : ℝ)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hin.1 hin.2] with t ht
  exact Obar_eq t ht

/-- The reference with the chosen threshold acts first, natively, exactly at `t*`. -/
theorem ref_first_act (H : ℝ≥0) (hH : C.tstar ≤ H) :
    (((refRun C.a C.tstar).native H false).search 0).event = some (C.tstar, 1) := by
  let R := refRun C.a C.tstar
  have hT := loc.hT0
  have hst (t : ℝ) (ht : t ∈ Icc 0 loc.T0) : scoreL (R.state t) = Obar t := by
    unfold Obar ybar; rw [unique_window C.a (1/4) C.tstar 0 t ht]
  have hsc (t : ℝ) (ht : t ∈ Icc 0 loc.T0) : R.reads.scores false (R.realPath t) 1 = Obar t := by
    rw [ref_score, ← scoreL_apply, hst t ht]
  have hguard (t : ℝ) (j : Fin 3) : R.reads.guards false (R.realPath t) j =
      if j = 1 then R.reads.scores false (R.realPath t) 1 - (C.a : ℝ) else -1 := by
    change (if (mind 1 C.a).reads.outputs j then R.reads.scores false (R.realPath t) j - ((C.a : ℚ) : ℝ) else -1) = _
    by_cases hj : j = 1
    · subst hj; simp [mind, RationalMind.toInstance, data]
    · have : (mind 1 C.a).reads.outputs j = false := by
        fin_cases j <;> simp_all [mind, RationalMind.toInstance, data]
      rw [this, ite_eq_right hj]; rfl
  have hts : C.tstar ∈ Icc 0 loc.T0 := ⟨C.ht0.le, (C.htδ.trans_le C.hδT).le⟩
  obtain ⟨t, ht, he⟩ := native_first_certificate ((R.native H false).search 0) 1
    (L := C.tstar) (U := C.tstar) (by rw [(R.native H false).initial_release]; exact C.ht0.le)
    hH
    (fun s hs hlt j ↦ by
      rw [(R.native H false).initial_release] at hs
      rw [hguard]
      split_ifs with hj
      · rw [hsc s ⟨hs, hlt.le.trans hts.2⟩]; linarith [C.hbefore s ⟨hs, hlt⟩]
      · norm_num)
    (by rw [hguard, ite_eq_left rfl, hsc _ hts, C.hcross, sub_self])
    (fun s hs j hj hq ↦ by rw [hguard, ite_eq_right hj] at hq; norm_num at hq)
  have : t = C.tstar := le_antisymm ht.2 ht.1
  rw [this] at he
  exact he

end
end MindFormal.A705SupportPrograms.Return
