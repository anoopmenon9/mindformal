import MindFormal.Tools.A705SupportChoices.FiveExp

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9 tools: two barriers with no mind in them. The second-order trace barrier: a
path following `r' = λ(x - r)` whose driver is below the exponential mixture
`e^{-ν(s-a)} m + (1-e^{-ν(s-a)}) T + p` stays below the closed-form double convolution.
The relaxation barrier: a path whose drift is `-α y + g` with `α ∈ [αl, αh]`, `αl > 0`,
`g ≤ gh` stays below the exponential supersolution towards `gh/α`. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory

/-- The double-convolution barrier. -/
def trBar (a ν l m T r p : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-l * (t - a)) * r + (1 - Real.exp (-l * (t - a))) * (T + p) +
    (m - T) * (l / (l - ν)) * (Real.exp (-ν * (t - a)) - Real.exp (-l * (t - a)))

/-- Its driver. -/
def trDrv (a ν m T p : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-ν * (t - a)) * m + (1 - Real.exp (-ν * (t - a))) * T + p

theorem trBar_deriv {a ν l m T r p : ℝ} (hne : l ≠ ν) (t : ℝ) :
    HasDerivAt (trBar a ν l m T r p) (l * (trDrv a ν m T p t - trBar a ν l m T r p t)) t := by
  have hl : HasDerivAt (fun t ↦ Real.exp (-l * (t - a))) (-l * Real.exp (-l * (t - a))) t := by
    have h := ((hasDerivAt_id' t).sub_const a).const_mul (-l)
    have := h.exp
    convert this using 1; ring
  have hn : HasDerivAt (fun t ↦ Real.exp (-ν * (t - a))) (-ν * Real.exp (-ν * (t - a))) t := by
    have h := ((hasDerivAt_id' t).sub_const a).const_mul (-ν)
    have := h.exp
    convert this using 1; ring
  have hd : HasDerivAt (trBar a ν l m T r p)
      ((-l * Real.exp (-l * (t - a))) * r + (-(-l * Real.exp (-l * (t - a)))) * (T + p) +
        (m - T) * (l / (l - ν)) * ((-ν * Real.exp (-ν * (t - a))) - (-l * Real.exp (-l * (t - a))))) t :=
    ((hl.mul_const r).add ((hl.const_sub 1).mul_const (T + p))).add
      ((hn.sub hl).const_mul ((m - T) * (l / (l - ν))))
  convert hd using 1
  unfold trBar trDrv
  have hlν : l - ν ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  ring

/-- The second-order trace barrier. -/
theorem trace2_upper {a b ν l m T r0 p : ℝ} (hl : 0 < l) (hne : l ≠ ν) (hab : a ≤ b)
    (x r : ℝ → ℝ) (hx : ContinuousOn x (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hinc : ∀ s ∈ Icc a b, r b - r s = ∫ w in s..b, l * (x w - r w))
    (hxb : ∀ s ∈ Icc a b, x s ≤ trDrv a ν m T p s) (hr0 : r a ≤ r0) :
    r b ≤ trBar a ν l m T r0 p b := by
  set B := trBar a ν l m T r0 p
  set X := trDrv a ν m T p
  have hBc : Continuous B := by
    unfold B trBar; fun_prop
  have hXc : Continuous X := by
    unfold X trDrv; fun_prop
  have hD : ContinuousOn (fun w ↦ l * (x w - r w) - l * (X w - B w)) (Icc a b) :=
    (continuousOn_const.mul (hx.sub hr)).sub (continuousOn_const.mul
      ((hXc.sub hBc).continuousOn))
  have hDi : IntervalIntegrable (fun w ↦ l * (x w - r w) - l * (X w - B w)) volume a b :=
    hD.intervalIntegrable_of_Icc hab
  have hxr : IntervalIntegrable (fun w ↦ l * (x w - r w)) volume a b :=
    (continuousOn_const.mul (hx.sub hr)).intervalIntegrable_of_Icc hab
  have hXB : Continuous fun w ↦ l * (X w - B w) := continuous_const.mul (hXc.sub hBc)
  have hw := barrier_nonpos hab (fun s ↦ r s - B s) (fun w ↦ l * (x w - r w) - l * (X w - B w))
    (hr.sub hBc.continuousOn) hDi
    (fun s hs ↦ by
      have h1 := hinc s hs
      have h2 : B b - B s = ∫ w in s..b, l * (X w - B w) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ trBar_deriv hne w)
          (hXB.intervalIntegrable _ _)).symm
      have hsub : uIcc s b ⊆ uIcc a b := by
        rw [uIcc_of_le hs.2, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 le_rfl
      rw [intervalIntegral.integral_sub (hxr.mono_set hsub) (hXB.intervalIntegrable _ _)]
      linarith)
    (fun s hs hpos ↦ by
      have := hxb s (Ioo_subset_Icc_self hs)
      nlinarith)
    (by
      have : B a = r0 := by simp [B, trBar]
      linarith)
  linarith

/-- The supersolution of a relaxation with rate in `[αl, αh]`, `αl > 0`, and forcing at
most `gh`, from `U0`. -/
def relaxInf (al ah gh : ℝ) : ℝ := if 0 ≤ gh then gh / al else gh / ah
def relaxRate (al ah gh U0 : ℝ) : ℝ := if relaxInf al ah gh ≤ U0 then al else ah
def relaxBar (a al ah gh U0 : ℝ) (t : ℝ) : ℝ :=
  relaxInf al ah gh + (U0 - relaxInf al ah gh) * Real.exp (-relaxRate al ah gh U0 * (t - a))

theorem relaxBar_deriv (a al ah gh U0 t : ℝ) :
    HasDerivAt (relaxBar a al ah gh U0)
      (-relaxRate al ah gh U0 * ((U0 - relaxInf al ah gh) * Real.exp (-relaxRate al ah gh U0 * (t - a)))) t := by
  unfold relaxBar
  have h := ((hasDerivAt_id' t).sub_const a).const_mul (-relaxRate al ah gh U0)
  have := (h.exp.const_mul (U0 - relaxInf al ah gh)).const_add (relaxInf al ah gh)
  convert this using 1; ring

/-- The supersolution property. -/
theorem relaxBar_super {a al ah gh U0 α g t : ℝ} (hal : 0 < al) (halh : al ≤ ah)
    (hα : al ≤ α ∧ α ≤ ah) (hg : g ≤ gh) :
    -α * relaxBar a al ah gh U0 t + g ≤
      -relaxRate al ah gh U0 * ((U0 - relaxInf al ah gh) * Real.exp (-relaxRate al ah gh U0 * (t - a))) := by
  have hE := Real.exp_pos (-relaxRate al ah gh U0 * (t - a))
  set E := Real.exp (-relaxRate al ah gh U0 * (t - a))
  have hinf : g ≤ α * relaxInf al ah gh := by
    unfold relaxInf
    split_ifs with h0
    · have : gh ≤ α * (gh / al) := by
        rw [mul_div_assoc', le_div_iff₀ hal]; nlinarith [hα.1]
      linarith
    · have : gh ≤ α * (gh / ah) := by
        have hah : 0 < ah := hal.trans_le halh
        rw [mul_div_assoc', le_div_iff₀ hah]; nlinarith [hα.2]
      linarith
  have hrate : (relaxRate al ah gh U0 - α) * (U0 - relaxInf al ah gh) ≤ 0 := by
    unfold relaxRate
    split_ifs with h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hα.1]) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hα.2]) (by linarith [not_le.mp h])
  unfold relaxBar
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hrate hE.le]

/-- The relaxation barrier. -/
theorem relax_upper {a b al ah gh U0 : ℝ} (hab : a ≤ b) (hal : 0 < al) (halh : al ≤ ah)
    (y F : ℝ → ℝ) (hy : ContinuousOn y (Icc a b)) (hF : IntervalIntegrable F volume a b)
    (hinc : ∀ s ∈ Icc a b, y b - y s = ∫ w in s..b, F w)
    (hform : ∀ s ∈ Ioo a b, ∃ α g, al ≤ α ∧ α ≤ ah ∧ g ≤ gh ∧ F s = -α * y s + g)
    (hy0 : y a ≤ U0) : y b ≤ relaxBar a al ah gh U0 b := by
  set U := relaxBar a al ah gh U0
  set U' := fun t ↦ -relaxRate al ah gh U0 * ((U0 - relaxInf al ah gh) *
    Real.exp (-relaxRate al ah gh U0 * (t - a)))
  have hU'c : Continuous U' := by unfold U'; fun_prop
  have hUc : Continuous U := by unfold U relaxBar; fun_prop
  have hw := barrier_nonpos hab (fun s ↦ y s - U s) (fun w ↦ F w - U' w)
    (hy.sub hUc.continuousOn) (hF.sub (hU'c.intervalIntegrable _ _))
    (fun s hs ↦ by
      have h1 := hinc s hs
      have h2 : U b - U s = ∫ w in s..b, U' w :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ relaxBar_deriv a al ah gh U0 w)
          (hU'c.intervalIntegrable _ _)).symm
      have hsub : uIcc s b ⊆ uIcc a b := by
        rw [uIcc_of_le hs.2, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 le_rfl
      rw [intervalIntegral.integral_sub (hF.mono_set hsub) (hU'c.intervalIntegrable _ _)]
      linarith)
    (fun s hs hpos ↦ by
      obtain ⟨α, g, h1, h2, h3, h4⟩ := hform s hs
      have hsup := relaxBar_super (a := a) (U0 := U0) (t := s) hal halh ⟨h1, h2⟩ h3
      change 0 < y s - U s at hpos
      have hα0 : 0 ≤ α := hal.le.trans h1
      change F s - U' s ≤ 0
      rw [h4]
      have : -α * y s ≤ -α * U s := by nlinarith
      change -α * y s + g - U' s ≤ 0
      have : U' s = -relaxRate al ah gh U0 * ((U0 - relaxInf al ah gh) *
        Real.exp (-relaxRate al ah gh U0 * (s - a))) := rfl
      linarith)
    (by
      have : U a = U0 := by simp [U, relaxBar]
      linarith)
  linarith

/-- The supersolution stays between its start and its limit. -/
theorem relaxBar_between {a al ah gh U0 t : ℝ} (hal : 0 < al) (halh : al ≤ ah) (ht : a ≤ t) :
    relaxBar a al ah gh U0 t ≤ max U0 (relaxInf al ah gh) := by
  have hr : 0 < relaxRate al ah gh U0 := by
    unfold relaxRate; split_ifs <;> linarith
  have hE0 := Real.exp_pos (-relaxRate al ah gh U0 * (t - a))
  have hE1 : Real.exp (-relaxRate al ah gh U0 * (t - a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  unfold relaxBar
  rcases le_total (relaxInf al ah gh) U0 with h | h
  · have : (U0 - relaxInf al ah gh) * Real.exp (-relaxRate al ah gh U0 * (t - a)) ≤ U0 - relaxInf al ah gh := by
      nlinarith
    exact (by linarith : _ ≤ U0).trans (le_max_left _ _)
  · have : (U0 - relaxInf al ah gh) * Real.exp (-relaxRate al ah gh U0 * (t - a)) ≤ 0 := by
      nlinarith
    exact (by linarith : _ ≤ relaxInf al ah gh).trans (le_max_right _ _)

end
end MindFormal.A705SupportChoices
