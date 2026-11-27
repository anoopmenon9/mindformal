import MindFormal.Chapters.Ch06.MovingTargetComparison

set_option linter.style.header false

/-! (C8)'s scalar layer: a reflected activity with innovation excursion at most b'
and a target within B(s) of a nonnegative level x* stays within
e^{-νt}|x(0)-x*| + ν∫e^{-ν(t-w)}B(w)dw + 2b' of x*; reflection and restart are paid
inside the 2b'. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The convolution of a level plus a bounded excess. -/
theorem expConv_level_add (ν : ℝ) (x0 xs : ℝ) (B : ℝ → ℝ) (hB : Continuous B)
    (t : ℝ) :
    expConv ν x0 (fun w ↦ xs + B w) t = xs + Real.exp (-ν * t) * (x0 - xs) +
      ν * ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * B w := by
  rw [expConv_eq]
  have hsplit : (∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * (xs + B w)) =
      xs * (∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w))) +
        ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * B w := by
    have hc1 : Continuous fun w ↦ xs * Real.exp (-ν * (t - w)) := by fun_prop
    have hc2 : Continuous fun w ↦ Real.exp (-ν * (t - w)) * B w :=
      (by fun_prop : Continuous fun w ↦ Real.exp (-ν * (t - w))).mul hB
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    congr 1; funext w; ring
  have hexp : ν * ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) = 1 - Real.exp (-ν * t) := by
    have hd (w : ℝ) : HasDerivAt (fun w ↦ Real.exp (-ν * (t - w)))
        (ν * Real.exp (-ν * (t - w))) w := by
      have := (((hasDerivAt_id w).const_sub t).const_mul (-ν)).exp
      simp only [id] at this
      convert this using 1; ring
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w _ ↦ hd w) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  rw [hsplit, mul_add, mul_left_comm, hexp]; ring

/-- (C8) per coordinate. -/
theorem scalar_read_bound {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (hν : 0 < (ν : ℝ))
    (x w : C(HorizonTime H, ℝ)) (target : ℝ → ℝ) (xs b' : ℝ) (hxs : 0 ≤ xs) (hb' : 0 ≤ b')
    (B : ℝ → ℝ) (hB : Continuous B) (hB0 : ∀ s, 0 ≤ B s)
    (hx : ScalarDynamics hH x w (fun t ↦ ν * (target t - x.IccExtend hH t)))
    (htarget : ∀ s : HorizonTime H, 0 ≤ target s ∧ |target s - xs| ≤ B s)
    (hw : ∀ s, |w s - w ⟨0, le_rfl, hH⟩| ≤ b') (t : HorizonTime H) :
    |x t - xs| ≤ Real.exp (-ν * t) * |x ⟨0, le_rfl, hH⟩ - xs| +
      ν * (∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * B u) + 2 * b' := by
  set x0 := x ⟨0, le_rfl, hH⟩
  have hx0 : 0 ≤ x0 := hx.nonnegative _
  let hi : ℝ → ℝ := fun s ↦ xs + B s
  let lo : ℝ → ℝ := fun s ↦ max (xs - B s) 0
  have hhic : Continuous hi := continuous_const.add hB
  have hloc : Continuous lo := (continuous_const.sub hB).max continuous_const
  have hhi : IntervalIntegrable hi volume 0 H := hhic.intervalIntegrable _ _
  have hlo : IntervalIntegrable lo volume 0 H := hloc.intervalIntegrable _ _
  have henc := scalar_path_enclosure hH ν x w target lo hi hlo hhi hx t (by
    intro s _
    have h1 := (htarget s).1
    have h2 := abs_le.mp (htarget s).2
    refine ⟨?_, ?_⟩
    · change max (xs - B s) 0 ≤ target s
      exact max_le (by linarith) h1
    · change target s ≤ xs + B s
      linarith)
  have hdev (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) :
      |scalarOUPath hH ν c hc x0 w t - scalarOUPath hH ν c hc x0 0 t| ≤ 2 * b' :=
    scalarOUPath_deviation hH ν c hc hx0 hb' w t (fun s _ ↦ hw s)
  have hzhi := scalarOUPath_zero hH ν hi hhi (fun s _ ↦ add_nonneg hxs (hB0 s)) hx0 t
  have hzlo := scalarOUPath_zero hH ν lo hlo (fun s _ ↦ le_max_right _ _) hx0 t
  have hup : x t ≤ expConv ν x0 hi t + 2 * b' := by
    have := (abs_le.mp (hdev hi hhi)).2
    rw [hzhi] at this; linarith [henc.2]
  have hlow : expConv ν x0 lo t - 2 * b' ≤ x t := by
    have := (abs_le.mp (hdev lo hlo)).1
    rw [hzlo] at this; linarith [henc.1]
  have ht0 : (0 : ℝ) ≤ t := t.property.1
  have hmono : expConv ν x0 (fun s ↦ xs + -B s) t ≤ expConv ν x0 lo t :=
    expConv_mono hν ht0 le_rfl ((continuous_const.add hB.neg).intervalIntegrable _ _)
      (hloc.intervalIntegrable _ _) (fun s _ ↦ by
        change xs + -B s ≤ max (xs - B s) 0
        exact le_max_of_le_left (by linarith))
  have hE1 := expConv_level_add ν x0 xs B hB t
  have hE2 := expConv_level_add ν x0 xs (fun s ↦ -B s) hB.neg t
  have hneg : (∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * -B u) =
      -∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * B u := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext u; ring
  rw [hneg] at hE2
  have hexp0 : 0 ≤ Real.exp (-ν * t) := (Real.exp_pos _).le
  have habs1 : Real.exp (-ν * t) * (x0 - xs) ≤ Real.exp (-ν * t) * |x0 - xs| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hexp0
  have habs2 : -(Real.exp (-ν * t) * |x0 - xs|) ≤ Real.exp (-ν * t) * (x0 - xs) := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (x0 - xs)) hexp0
    linarith
  change expConv ν x0 (fun w ↦ xs + B w) t = _ at hE1
  rw [abs_le]
  constructor
  · have : expConv ν x0 (fun s ↦ xs + -B s) t - 2 * b' ≤ x t := by linarith
    rw [hE2] at this
    nlinarith
  · have : x t ≤ expConv ν x0 (fun w ↦ xs + B w) t + 2 * b' := hup
    rw [hE1] at this
    nlinarith

/-- The activity cap: a target never above `hi ≥ 0` keeps x ≤ max(x(0), hi) + 2b'. -/
theorem scalar_cap {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (hν : 0 < (ν : ℝ))
    (x w : C(HorizonTime H, ℝ)) (target : ℝ → ℝ) (hi b' : ℝ) (hhi : 0 ≤ hi) (hb' : 0 ≤ b')
    (hx : ScalarDynamics hH x w (fun t ↦ ν * (target t - x.IccExtend hH t)))
    (htarget : ∀ s : HorizonTime H, 0 ≤ target s ∧ target s ≤ hi)
    (hw : ∀ s, |w s - w ⟨0, le_rfl, hH⟩| ≤ b') (t : HorizonTime H) :
    x t ≤ max (x ⟨0, le_rfl, hH⟩) hi + 2 * b' := by
  set x0 := x ⟨0, le_rfl, hH⟩
  have hx0 : 0 ≤ x0 := hx.nonnegative _
  have hc : IntervalIntegrable (fun _ : ℝ ↦ hi) volume 0 H := intervalIntegrable_const
  have henc := scalar_path_enclosure hH ν x w target (fun _ ↦ 0) (fun _ ↦ hi)
    intervalIntegrable_const hc hx t (fun s _ ↦ htarget s)
  have hdev := scalarOUPath_deviation hH ν (fun _ ↦ hi) hc hx0 hb' w t (fun s _ ↦ hw s)
  have hz := scalarOUPath_zero hH ν (fun _ ↦ hi) hc (fun _ _ ↦ hhi) hx0 t
  have hb := expConv_bounds hν t.property.1 hx0 (intervalIntegrable_const (c := hi))
    (fun _ _ ↦ hhi) (fun _ _ ↦ le_rfl) (M := hi)
  rw [hz] at hdev
  have := (abs_le.mp hdev).2
  linarith [henc.2, hb.2]

/-- A reflected scalar dynamics restarted at an interior time. -/
theorem scalarDynamics_shift {H : ℝ} (hH : 0 ≤ H) {c : ℝ} (hc : 0 ≤ c) (hcH : c ≤ H)
    (x w : C(HorizonTime H, ℝ)) (f : ℝ → ℝ) (hx : ScalarDynamics hH x w f) :
    let sh : C(HorizonTime (H - c), HorizonTime H) :=
      ⟨fun t ↦ ⟨c + t, by linarith [t.property.1], by linarith [t.property.2]⟩, by fun_prop⟩
    ScalarDynamics (sub_nonneg.mpr hcH) (x.comp sh) (w.comp sh) (fun s ↦ f (c + s)) := by
  intro sh
  obtain ⟨hint, ⟨k, hk0, hkm, hkf, heq⟩, hnn⟩ := hx
  have hHc : 0 ≤ H - c := sub_nonneg.mpr hcH
  refine ⟨?_, ⟨k.comp sh - ContinuousMap.const _ (k ⟨c, hc, hcH⟩), ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h1 : IntervalIntegrable f volume c H := by
      apply hint.mono_set
      rw [uIcc_of_le hcH, uIcc_of_le hH]; exact Icc_subset_Icc hc le_rfl
    have := h1.comp_add_left c
    simpa [add_sub_cancel] using this
  · change k (sh ⟨0, le_rfl, hHc⟩) - k ⟨c, hc, hcH⟩ = 0
    have : sh ⟨0, le_rfl, hHc⟩ = ⟨c, hc, hcH⟩ := Subtype.ext (by simp [sh])
    rw [this, sub_self]
  · intro a b hab
    change k (sh a) - k ⟨c, hc, hcH⟩ ≤ k (sh b) - k ⟨c, hc, hcH⟩
    have : sh a ≤ sh b := by
      change c + (a : ℝ) ≤ c + (b : ℝ); linarith [show (a : ℝ) ≤ b from hab]
    linarith [hkm this]
  · intro a b hab hpos
    change k (sh a) - k ⟨c, hc, hcH⟩ = k (sh b) - k ⟨c, hc, hcH⟩
    have := hkf (sh a) (sh b) (by change c + (a : ℝ) ≤ c + (b : ℝ); linarith
      [show (a : ℝ) ≤ b from hab]) (by
        intro t ht
        have hta : (0 : ℝ) ≤ t - c := by
          have : c + (a : ℝ) ≤ t := ht.1; linarith [a.property.1]
        have htb : t - c ≤ H - c := by
          have : (t : ℝ) ≤ c + (b : ℝ) := ht.2; linarith [b.property.2]
        have hmem : (⟨t - c, hta, htb⟩ : HorizonTime (H - c)) ∈ Icc a b := by
          constructor
          · change (a : ℝ) ≤ t - c; have : c + (a : ℝ) ≤ t := ht.1; linarith
          · change t - c ≤ (b : ℝ); have : (t : ℝ) ≤ c + (b : ℝ) := ht.2; linarith
        have h := hpos _ hmem
        have he : sh ⟨t - c, hta, htb⟩ = t := Subtype.ext (by simp [sh])
        change 0 < x (sh _) at h
        rwa [he] at h)
    linarith
  · intro t
    have h1 := heq (sh t)
    have h0 := heq ⟨c, hc, hcH⟩
    have hsplit : (∫ s in (0 : ℝ)..((sh t : HorizonTime H) : ℝ), f s) =
        (∫ s in (0 : ℝ)..c, f s) + ∫ s in (0 : ℝ)..(t : ℝ), f (c + s) := by
      change (∫ s in (0 : ℝ)..(c + t), f s) = _
      have hi1 : IntervalIntegrable f volume 0 c := hint.mono_set (by
        rw [uIcc_of_le hc, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl hcH)
      have hi2 : IntervalIntegrable f volume c (c + t) := hint.mono_set (by
        rw [uIcc_of_le (by linarith [t.property.1]), uIcc_of_le hH]
        exact Icc_subset_Icc hc (by linarith [t.property.2]))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_comp_add_left f c]
      simp
    have hsh0 : sh ⟨0, le_rfl, hHc⟩ = ⟨c, hc, hcH⟩ := Subtype.ext (by simp [sh])
    change x (sh t) = x (sh ⟨0, le_rfl, hHc⟩) + (∫ s in (0 : ℝ)..(t : ℝ), f (c + s)) +
      (w (sh t) - w (sh ⟨0, le_rfl, hHc⟩)) + (k (sh t) - k ⟨c, hc, hcH⟩)
    rw [hsh0, h1, h0, hsplit]
    ring
  · intro t; exact hnn _

end
end MindFormal.A798CoPresentRecruit
