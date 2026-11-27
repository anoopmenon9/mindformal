import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38 tools: rational Taylor bounds on `e^{-z}` for `0 ≤ z ≤ 1`, and the four approach
lemmas for a scalar `Y` with `Y t − Y a = ∫ f`: a drift at least `c (L − Y)` below `L` lifts `Y`
along the exponential toward `L`; a drift at most `c (U − Y)` below `U` and nonpositive above it
keeps `Y` under the exponential toward `U`. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory

/-- The quartic Taylor bounds of `e^{-z}`. -/
def expLo (z : ℚ) : ℚ := 1 - z + z ^ 2 / 2 - z ^ 3 / 6 - 5 / 96 * z ^ 4
def expHi (z : ℚ) : ℚ := 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + 5 / 96 * z ^ 4

theorem exp_taylor {z : ℚ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    ((expLo z : ℚ) : ℝ) ≤ Real.exp (-(z : ℝ)) ∧ Real.exp (-(z : ℝ)) ≤ ((expHi z : ℚ) : ℝ) := by
  have hz0 : (0 : ℝ) ≤ z := by exact_mod_cast h0
  have hz1 : (z : ℝ) ≤ 1 := by exact_mod_cast h1
  have habs : |(-(z : ℝ))| ≤ 1 := by rw [abs_neg, abs_of_nonneg hz0]; exact hz1
  have hb := Real.exp_bound habs (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
    abs_neg, abs_of_nonneg hz0] at hb
  rw [abs_le] at hb
  simp only [expLo, expHi]
  push_cast
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2]

variable {ta t1 c : ℝ} (Y f : ℝ → ℝ)

theorem exp_decay_integral (c ta a b : ℝ) :
    ∫ s in a..b, c * Real.exp (-c * (s - ta)) = Real.exp (-c * (a - ta)) - Real.exp (-c * (b - ta)) := by
  have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun s ↦ -Real.exp (-c * (s - ta)))
      (c * Real.exp (-c * (s - ta))) s := by
    intro s _
    have h1 : HasDerivAt (fun s ↦ -c * (s - ta)) (-c) s := by
      have := ((hasDerivAt_id s).sub_const ta).const_mul (-c)
      simpa using this
    have := h1.exp.neg
    convert this using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s ↦ c * Real.exp (-c * (s - ta))).intervalIntegrable _ _)]
  ring

/-- A primitive is continuous. -/
theorem primitive_continuousOn (hint : IntervalIntegrable f volume ta t1) (hta : ta ≤ t1)
    (hY : ∀ t ∈ Icc ta t1, Y t - Y ta = ∫ s in ta..t, f s) : ContinuousOn Y (Icc ta t1) := by
  have hint' : IntegrableOn f (uIcc ta t1) volume := (intervalIntegrable_iff_integrableOn_Icc_of_le hta).mp hint |>.mono_set (by rw [uIcc_of_le hta])
  have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint'
  rw [uIcc_of_le hta] at hp
  have he : EqOn Y (fun t ↦ Y ta + ∫ s in ta..t, f s) (Icc ta t1) := by
    intro t ht; simp only; rw [← hY t ht]; ring
  exact (continuousOn_const.add hp).congr he

theorem incr_of_primitive (hint : IntervalIntegrable f volume ta t1) (hta : ta ≤ t1)
    (hY : ∀ t ∈ Icc ta t1, Y t - Y ta = ∫ s in ta..t, f s) (a : ℝ) (ha : a ∈ Icc ta t1) :
    Y t1 - Y a = ∫ s in a..t1, f s := by
  have h1 := hY t1 ⟨hta, le_rfl⟩
  have h2 := hY a ha
  have hi1 : IntervalIntegrable f volume ta a := hint.mono_set (by
    rw [uIcc_of_le ha.1, uIcc_of_le hta]; exact Icc_subset_Icc le_rfl ha.2)
  have hi2 : IntervalIntegrable f volume a t1 := hint.mono_set (by
    rw [uIcc_of_le ha.2, uIcc_of_le hta]; exact Icc_subset_Icc ha.1 le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at h1
  linarith

/-- Lifted toward `L` along the exponential at rate at least `c`. -/
theorem approach_lower {L y0 : ℝ} (hc : 0 ≤ c) (hta : ta ≤ t1)
    (hint : IntervalIntegrable f volume ta t1)
    (hY : ∀ t ∈ Icc ta t1, Y t - Y ta = ∫ s in ta..t, f s) (hy0 : y0 ≤ Y ta) (hyL : y0 ≤ L)
    (hf : ∀ s ∈ Icc ta t1, Y s < L → c * (L - Y s) ≤ f s) :
    L - (L - y0) * Real.exp (-c * (t1 - ta)) ≤ Y t1 := by
  by_cases hc0 : c = 0
  · subst hc0
    have hmono : ∀ s ∈ Icc ta t1, Y s < L → 0 ≤ f s := fun s hs h ↦ by simpa using hf s hs h
    let w : ℝ → ℝ := fun t ↦ min y0 L - Y t
    have hw := barrier_upper_le (b := 0) hta w (fun s ↦ -f s) (fun _ ↦ 0) (fun _ ↦ 0)
      (continuousOn_const.sub (primitive_continuousOn Y f hint hta hY)) hint.neg
      intervalIntegrable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
      (fun a ha _ ↦ by
        have := incr_of_primitive Y f hint hta hY a ha
        simp only [w, intervalIntegral.integral_neg]; linarith)
      (fun s hs hpos ↦ by
        have : Y s < L := by simp only [w] at hpos; linarith [min_le_right y0 L]
        linarith [hmono s hs this])
      (by simp only [w]; linarith [min_le_left y0 L])
    simp only [w, intervalIntegral.integral_zero, mul_zero, add_zero] at hw
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_sub_cancel]
    linarith [min_eq_left hyL]
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  let bnd : ℝ → ℝ := fun t ↦ L - (L - y0) * Real.exp (-c * (t - ta))
  let w : ℝ → ℝ := fun t ↦ bnd t - Y t
  let D : ℝ → ℝ := fun s ↦ (L - y0) * (c * Real.exp (-c * (s - ta))) - f s
  have hbc : Continuous bnd := by fun_prop
  have hDi : IntervalIntegrable D volume ta t1 :=
    (((by fun_prop : Continuous fun s ↦ (L - y0) * (c * Real.exp (-c * (s - ta))))).intervalIntegrable _ _).sub hint
  have hw := barrier_upper_le (b := 0) hta w D (fun _ ↦ 0) (fun _ ↦ 0)
    (hbc.continuousOn.sub (primitive_continuousOn Y f hint hta hY)) hDi
    intervalIntegrable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a ha _ ↦ by
      have h1 := incr_of_primitive Y f hint hta hY a ha
      have h2 := exp_decay_integral c ta a t1
      have hi1 : IntervalIntegrable (fun s ↦ (L - y0) * (c * Real.exp (-c * (s - ta)))) volume a t1 :=
        (by fun_prop : Continuous fun s ↦ (L - y0) * (c * Real.exp (-c * (s - ta)))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable f volume a t1 := hint.mono_set (by
        rw [uIcc_of_le ha.2, uIcc_of_le hta]; exact Icc_subset_Icc ha.1 le_rfl)
      simp only [w, bnd, D, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, h2]
      simp only [sub_zero, add_zero]
      linarith)
    (fun s hs hpos ↦ by
      simp only [w, bnd] at hpos
      have he : 0 ≤ (L - y0) * Real.exp (-c * (s - ta)) := mul_nonneg (by linarith) (Real.exp_pos _).le
      have hlt : Y s < L := by linarith
      have := hf s hs hlt
      simp only [D]
      nlinarith)
    (by simp only [w, bnd, sub_self, mul_zero, Real.exp_zero, mul_one]; linarith)
  simp only [w, bnd, intervalIntegral.integral_zero, mul_zero, add_zero] at hw
  linarith

/-- Never pushed below `L` once at or above it, when the drift is positive below `L`. -/
theorem approach_floor {L : ℝ} (hta : ta ≤ t1) (hint : IntervalIntegrable f volume ta t1)
    (hY : ∀ t ∈ Icc ta t1, Y t - Y ta = ∫ s in ta..t, f s) (hy : L ≤ Y ta)
    (hf : ∀ s ∈ Icc ta t1, Y s < L → 0 ≤ f s) : L ≤ Y t1 := by
  let w : ℝ → ℝ := fun t ↦ L - Y t
  have hw := barrier_upper_le (b := 0) hta w (fun s ↦ -f s) (fun _ ↦ 0) (fun _ ↦ 0)
    (continuousOn_const.sub (primitive_continuousOn Y f hint hta hY)) hint.neg
    intervalIntegrable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a ha _ ↦ by
      have := incr_of_primitive Y f hint hta hY a ha
      simp only [w, intervalIntegral.integral_neg]; linarith)
    (fun s hs hpos ↦ by
      have : Y s < L := by simp only [w] at hpos; linarith
      linarith [hf s hs this])
    (by simp only [w]; linarith)
  simp only [w, intervalIntegral.integral_zero, mul_zero, add_zero] at hw
  linarith

/-- Kept under the exponential toward `U` at rate at most `c`, when the drift is nonpositive above `U`. -/
theorem approach_upper {U y1 : ℝ} (hc : 0 ≤ c) (hta : ta ≤ t1)
    (hint : IntervalIntegrable f volume ta t1)
    (hY : ∀ t ∈ Icc ta t1, Y t - Y ta = ∫ s in ta..t, f s) (hy1 : Y ta ≤ y1) (hyU : y1 ≤ U)
    (hf : ∀ s ∈ Icc ta t1, (Y s ≤ U → f s ≤ c * (U - Y s)) ∧ (U ≤ Y s → f s ≤ 0)) :
    Y t1 ≤ U - (U - y1) * Real.exp (-c * (t1 - ta)) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hmono : ∀ s ∈ Icc ta t1, f s ≤ 0 := fun s hs ↦ by
      rcases le_total (Y s) U with h | h
      · simpa using (hf s hs).1 h
      · exact (hf s hs).2 h
    let w : ℝ → ℝ := fun t ↦ Y t - y1
    have hw := barrier_upper_le (b := 0) hta w f (fun _ ↦ 0) (fun _ ↦ 0)
      ((primitive_continuousOn Y f hint hta hY).sub continuousOn_const) hint
      intervalIntegrable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
      (fun a ha _ ↦ by
        have := incr_of_primitive Y f hint hta hY a ha
        simp only [w]; linarith)
      (fun s hs _ ↦ hmono s hs)
      (by simp only [w]; linarith)
    simp only [w, intervalIntegral.integral_zero, mul_zero, add_zero] at hw
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_sub_cancel]
    linarith
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  let bnd : ℝ → ℝ := fun t ↦ U - (U - y1) * Real.exp (-c * (t - ta))
  let w : ℝ → ℝ := fun t ↦ Y t - bnd t
  let D : ℝ → ℝ := fun s ↦ f s - (U - y1) * (c * Real.exp (-c * (s - ta)))
  have hbc : Continuous bnd := by fun_prop
  have hDi : IntervalIntegrable D volume ta t1 :=
    hint.sub ((by fun_prop : Continuous fun s ↦ (U - y1) * (c * Real.exp (-c * (s - ta)))).intervalIntegrable _ _)
  have hw := barrier_upper_le (b := 0) hta w D (fun _ ↦ 0) (fun _ ↦ 0)
    ((primitive_continuousOn Y f hint hta hY).sub hbc.continuousOn) hDi
    intervalIntegrable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a ha _ ↦ by
      have h1 := incr_of_primitive Y f hint hta hY a ha
      have h2 := exp_decay_integral c ta a t1
      have hi1 : IntervalIntegrable (fun s ↦ (U - y1) * (c * Real.exp (-c * (s - ta)))) volume a t1 :=
        (by fun_prop : Continuous fun s ↦ (U - y1) * (c * Real.exp (-c * (s - ta)))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable f volume a t1 := hint.mono_set (by
        rw [uIcc_of_le ha.2, uIcc_of_le hta]; exact Icc_subset_Icc ha.1 le_rfl)
      simp only [w, bnd, D, intervalIntegral.integral_sub hi2 hi1, intervalIntegral.integral_const_mul, h2]
      simp only [sub_zero, add_zero]
      linarith)
    (fun s hs hpos ↦ by
      simp only [w, bnd] at hpos
      have he : 0 ≤ (U - y1) * Real.exp (-c * (s - ta)) := mul_nonneg (by linarith) (Real.exp_pos _).le
      simp only [D]
      rcases le_total (Y s) U with h | h
      · have := (hf s hs).1 h
        nlinarith
      · have := (hf s hs).2 h
        nlinarith [Real.exp_pos (-c * (s - ta))])
    (by simp only [w, bnd, sub_self, mul_zero, Real.exp_zero, mul_one]; linarith)
  simp only [w, bnd, intervalIntegral.integral_zero, mul_zero, add_zero] at hw
  linarith

/-- Never above its start once at or above `U`, when the drift is nonpositive above `U`. -/
theorem approach_ceiling {U y1 : ℝ} (hta : ta ≤ t1) (hint : IntervalIntegrable f volume ta t1)
    (hY : ∀ t ∈ Icc ta t1, Y t - Y ta = ∫ s in ta..t, f s) (hy1 : Y ta ≤ y1) (hUy : U ≤ y1)
    (hf : ∀ s ∈ Icc ta t1, U ≤ Y s → f s ≤ 0) : Y t1 ≤ y1 := by
  let w : ℝ → ℝ := fun t ↦ Y t - y1
  have hw := barrier_upper_le (b := 0) hta w f (fun _ ↦ 0) (fun _ ↦ 0)
    ((primitive_continuousOn Y f hint hta hY).sub continuousOn_const) hint
    intervalIntegrable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a ha _ ↦ by
      have := incr_of_primitive Y f hint hta hY a ha
      simp only [w]; linarith)
    (fun s hs hpos ↦ hf s hs (by simp only [w] at hpos; linarith))
    (by simp only [w]; linarith)
  simp only [w, intervalIntegral.integral_zero, mul_zero, add_zero] at hw
  linarith

end
end MindFormal.A705SharedDescriptions

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory Filter Topology

/-- A continuous inequality on a half-open interval holds at its right end. -/
theorem le_at_right_end {ta t1 : ℝ} (hlt : ta < t1) {g h : ℝ → ℝ} (hg : ContinuousOn g (Icc ta t1))
    (hh : ContinuousOn h (Icc ta t1)) (H : ∀ t ∈ Ico ta t1, g t ≤ h t) : g t1 ≤ h t1 := by
  have hcl : t1 ∈ closure (Ico ta t1) := by rw [closure_Ico hlt.ne]; exact ⟨hlt.le, le_rfl⟩
  have hsub : Ico ta t1 ⊆ Icc ta t1 := Ico_subset_Icc_self
  exact ContinuousWithinAt.closure_le hcl ((hg t1 ⟨hlt.le, le_rfl⟩).mono hsub)
    ((hh t1 ⟨hlt.le, le_rfl⟩).mono hsub) H

variable {ta t1 c : ℝ} (Y f : ℝ → ℝ)

/-- `approach_lower` with the drift bound on the half-open interval only. -/
theorem approach_lower' {L y0 : ℝ} (hc : 0 ≤ c) (hta : ta ≤ t1)
    (hint : IntervalIntegrable f volume ta t1)
    (hY : ∀ t ∈ Icc ta t1, Y t - Y ta = ∫ s in ta..t, f s) (hy0 : y0 ≤ Y ta) (hyL : y0 ≤ L)
    (hf : ∀ s ∈ Ico ta t1, Y s < L → c * (L - Y s) ≤ f s) :
    L - (L - y0) * Real.exp (-c * (t1 - ta)) ≤ Y t1 := by
  rcases eq_or_lt_of_le hta with he | hlt
  · subst he; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith
  apply le_at_right_end hlt (by fun_prop) (primitive_continuousOn Y f hint hta hY)
  intro t ht
  have hint' : IntervalIntegrable f volume ta t := hint.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hta]; exact Icc_subset_Icc le_rfl ht.2.le)
  exact approach_lower Y f hc ht.1 hint' (fun u hu ↦ hY u ⟨hu.1, hu.2.trans ht.2.le⟩) hy0 hyL
    (fun s hs h ↦ hf s ⟨hs.1, hs.2.trans_lt ht.2⟩ h)

theorem approach_floor' {L : ℝ} (hta : ta ≤ t1) (hint : IntervalIntegrable f volume ta t1)
    (hY : ∀ t ∈ Icc ta t1, Y t - Y ta = ∫ s in ta..t, f s) (hy : L ≤ Y ta)
    (hf : ∀ s ∈ Ico ta t1, Y s < L → 0 ≤ f s) : L ≤ Y t1 := by
  rcases eq_or_lt_of_le hta with he | hlt
  · subst he; exact hy
  apply le_at_right_end hlt continuousOn_const (primitive_continuousOn Y f hint hta hY)
  intro t ht
  have hint' : IntervalIntegrable f volume ta t := hint.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hta]; exact Icc_subset_Icc le_rfl ht.2.le)
  exact approach_floor Y f ht.1 hint' (fun u hu ↦ hY u ⟨hu.1, hu.2.trans ht.2.le⟩) hy
    (fun s hs h ↦ hf s ⟨hs.1, hs.2.trans_lt ht.2⟩ h)

theorem approach_upper' {U y1 : ℝ} (hc : 0 ≤ c) (hta : ta ≤ t1)
    (hint : IntervalIntegrable f volume ta t1)
    (hY : ∀ t ∈ Icc ta t1, Y t - Y ta = ∫ s in ta..t, f s) (hy1 : Y ta ≤ y1) (hyU : y1 ≤ U)
    (hf : ∀ s ∈ Ico ta t1, (Y s ≤ U → f s ≤ c * (U - Y s)) ∧ (U ≤ Y s → f s ≤ 0)) :
    Y t1 ≤ U - (U - y1) * Real.exp (-c * (t1 - ta)) := by
  rcases eq_or_lt_of_le hta with he | hlt
  · subst he; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith
  apply le_at_right_end hlt (primitive_continuousOn Y f hint hta hY) (by fun_prop)
  intro t ht
  have hint' : IntervalIntegrable f volume ta t := hint.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hta]; exact Icc_subset_Icc le_rfl ht.2.le)
  exact approach_upper Y f hc ht.1 hint' (fun u hu ↦ hY u ⟨hu.1, hu.2.trans ht.2.le⟩) hy1 hyU
    (fun s hs ↦ hf s ⟨hs.1, hs.2.trans_lt ht.2⟩)

theorem approach_ceiling' {U y1 : ℝ} (hta : ta ≤ t1) (hint : IntervalIntegrable f volume ta t1)
    (hY : ∀ t ∈ Icc ta t1, Y t - Y ta = ∫ s in ta..t, f s) (hy1 : Y ta ≤ y1) (hUy : U ≤ y1)
    (hf : ∀ s ∈ Ico ta t1, U ≤ Y s → f s ≤ 0) : Y t1 ≤ y1 := by
  rcases eq_or_lt_of_le hta with he | hlt
  · subst he; exact hy1
  apply le_at_right_end hlt (primitive_continuousOn Y f hint hta hY) continuousOn_const
  intro t ht
  have hint' : IntervalIntegrable f volume ta t := hint.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hta]; exact Icc_subset_Icc le_rfl ht.2.le)
  exact approach_ceiling Y f ht.1 hint' (fun u hu ↦ hY u ⟨hu.1, hu.2.trans ht.2.le⟩) hy1 hUy
    (fun s hs h ↦ hf s ⟨hs.1, hs.2.trans_lt ht.2⟩ h)

end
end MindFormal.A705SharedDescriptions
