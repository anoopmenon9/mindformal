/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.ActivityConvolution
import MindFormal.Tools.A595Carried.ConvolutionRestart
import MindFormal.Tools.A595Carried.ConvolutionDifference
set_option linter.style.header false

/-! Paper 2, long-run attention, (21)–(25): the fixed-target, zero-innovation reference of an item
refreshed by visits. Visits begin at the times of a set `V` of nonnegative times at least `ρ`
apart; each holds attention for the pause `ρ`. The reference solves `x̄' = ν(T̂ − x̄)` from `x₀`,
`T̂ = T_off + (T_att − T_off)q`, `q` the visits' pulse. With `T_off < x_need ≤ T_att` and
`x₀ ≥ T_off`, it stays at or above `x_need` through `H` exactly when it does so at `0`, at every
visit up to `H` and at `H`: the entering activity, the initial wait, every completed gap
(through the gap recursion `z' = e^{−νd}(z + Γ)`) and the terminal interval decide retention. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.propDecidable

/-- The visits' pulse: `1` during `[υ, υ + ρ)` after each visit `υ ∈ V`, else `0`. -/
def visitPulse (ρ : ℝ) (V : Set ℝ) (t : ℝ) : ℝ := if ∃ υ ∈ V, υ ≤ t ∧ t < υ + ρ then 1 else 0

/-- The reference along a pulse `q`. -/
def refRet (ν Toff Tatt x₀ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  expConv ν x₀ (fun u ↦ Toff + (Tatt - Toff) * q u) t

/-- Visits at least `ρ > 0` apart form a countable set. -/
theorem separated_countable {ρ : ℝ} (hρ : 0 < ρ) {V : Set ℝ}
    (hV : ∀ υ ∈ V, ∀ υ' ∈ V, υ ≠ υ' → ρ ≤ |υ - υ'|) : V.Countable := by
  have hinj : Set.InjOn (fun υ ↦ ⌊υ / ρ⌋) V := by
    intro υ hυ υ' hυ' he
    by_contra hne
    have h := hV υ hυ υ' hυ' hne
    have h1 := Int.floor_le (υ / ρ)
    have h2 := Int.lt_floor_add_one (υ / ρ)
    have h3 := Int.floor_le (υ' / ρ)
    have h4 := Int.lt_floor_add_one (υ' / ρ)
    simp only at he
    rw [he] at h1 h2
    have : |υ / ρ - υ' / ρ| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hρ, div_lt_one hρ] at this
    linarith
  exact Set.countable_iff_exists_injOn.mpr
    ⟨fun υ ↦ Encodable.encode ⌊υ / ρ⌋, Encodable.encode_injective.comp_injOn hinj⟩

theorem visitPulse_measurable {ρ : ℝ} {V : Set ℝ} (hV : V.Countable) :
    Measurable (visitPulse ρ V) := by
  have hS : MeasurableSet (⋃ υ ∈ V, Ico υ (υ + ρ)) :=
    MeasurableSet.biUnion hV fun υ _ ↦ measurableSet_Ico
  have he : visitPulse ρ V = (⋃ υ ∈ V, Ico υ (υ + ρ)).indicator 1 := by
    funext t
    unfold visitPulse
    by_cases h : ∃ υ ∈ V, υ ≤ t ∧ t < υ + ρ
    · simp only [h, ↓reduceIte]
      obtain ⟨υ, hυ, h1, h2⟩ := h
      rw [indicator_of_mem (show t ∈ ⋃ υ ∈ V, Ico υ (υ + ρ) from
        mem_iUnion₂.mpr ⟨υ, hυ, ⟨h1, h2⟩⟩)]; rfl
    · simp only [h, ↓reduceIte]; rw [indicator_of_notMem]
      intro hm
      obtain ⟨υ, hυ, h1, h2⟩ := mem_iUnion₂.mp hm
      exact h ⟨υ, hυ, h1, h2⟩
  rw [he]
  exact measurable_one.indicator hS

theorem visitPulse_mem (ρ : ℝ) (V : Set ℝ) (t : ℝ) :
    visitPulse ρ V t = 0 ∨ visitPulse ρ V t = 1 := by
  unfold visitPulse
  by_cases h : ∃ υ ∈ V, υ ≤ t ∧ t < υ + ρ
  · simp [h]
  · simp [h]

theorem target_integrable {ρ : ℝ} {V : Set ℝ} (hV : V.Countable) (Toff Tatt a b : ℝ) :
    IntervalIntegrable (fun u ↦ Toff + (Tatt - Toff) * visitPulse ρ V u) volume a b := by
  refine intervalIntegrable_const.add ((intervalIntegrable_const (c := |Tatt - Toff|)).mono_fun
    ((measurable_const.mul (visitPulse_measurable hV)).aestronglyMeasurable) ?_)
  refine Filter.Eventually.of_forall fun u ↦ ?_
  change ‖(Tatt - Toff) * visitPulse ρ V u‖ ≤ ‖|Tatt - Toff|‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs]
  rcases visitPulse_mem ρ V u with h | h <;> rw [h] <;> simp

/-- **A constant target on an open interval** gives the held-target curve at its end. -/
theorem expConv_const_on {ν x c t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) (T : ℝ → ℝ)
    (hT : ∀ s ∈ Ioo 0 t, T s = c) : expConv ν x T t = c + (x - c) * Real.exp (-ν * t) := by
  have hint : (∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * T w) =
      ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * c := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ by simp only [hT w hw]
  have hk : ν * ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * c =
      c * (1 - Real.exp (-ν * t)) := by
    rw [intervalIntegral.integral_mul_const]
    have hd : ∀ w ∈ uIcc 0 t, HasDerivAt (fun w ↦ Real.exp (-ν * (t - w)) / ν)
        (Real.exp (-ν * (t - w))) w := by
      intro w _
      have h1 : HasDerivAt (fun w ↦ -ν * (t - w)) ν w := by
        simpa using ((hasDerivAt_id w).const_sub t).const_mul (-ν)
      have := h1.exp.div_const ν
      rwa [mul_div_assoc, div_self hν.ne', mul_one] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun w ↦ Real.exp (-ν * (t - w))).intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero]
    field_simp
    ring
  rw [expConv_eq, hint, hk]
  ring

/-- The held-target curve stays between its start and its target. -/
theorem held_between {c x s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    min x c ≤ c + (x - c) * s := by
  rcases le_total x c with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

section Visits

variable {ν ρ Toff Tatt x₀ : ℝ} {V : Set ℝ}

/-- The reference restarted at a time `a ≥ 0`. -/
theorem refRet_restart (hV : V.Countable) {a s : ℝ} :
    refRet ν Toff Tatt x₀ (visitPulse ρ V) (a + s) =
      expConv ν (refRet ν Toff Tatt x₀ (visitPulse ρ V) a)
        (fun u ↦ Toff + (Tatt - Toff) * visitPulse ρ V (a + u)) s :=
  A595Carried.expConv_restart _ (target_integrable hV _ _ _ _) (target_integrable hV _ _ _ _)

/-- During a visit's pulse the reference moves toward `T_att`. -/
theorem refRet_attended (hν : 0 < ν) (hV : V.Countable) {υ s : ℝ} (hυ : υ ∈ V) (hs : 0 ≤ s)
    (hsρ : s ≤ ρ) :
    refRet ν Toff Tatt x₀ (visitPulse ρ V) (υ + s) =
      Tatt + (refRet ν Toff Tatt x₀ (visitPulse ρ V) υ - Tatt) * Real.exp (-ν * s) := by
  rw [refRet_restart hV]
  apply expConv_const_on hν hs
  intro u hu
  have : visitPulse ρ V (υ + u) = 1 := by
    have hP : ∃ w ∈ V, w ≤ υ + u ∧ υ + u < w + ρ :=
      ⟨υ, hυ, by linarith [hu.1], by linarith [hu.2]⟩
    unfold visitPulse
    simp only [hP, ↓reduceIte]
  rw [this]; ring

/-- Off every pulse the reference decays toward `T_off`. -/
theorem refRet_off (hν : 0 < ν) (hV : V.Countable) {a s : ℝ} (hs : 0 ≤ s)
    (hoff : ∀ u ∈ Ioo a (a + s), visitPulse ρ V u = 0) :
    refRet ν Toff Tatt x₀ (visitPulse ρ V) (a + s) =
      Toff + (refRet ν Toff Tatt x₀ (visitPulse ρ V) a - Toff) * Real.exp (-ν * s) := by
  rw [refRet_restart hV]
  apply expConv_const_on hν hs
  intro u hu
  rw [hoff (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩]; ring

/-- The reference stays at or above `T_off` when it starts there. -/
theorem refRet_ge_off (hν : 0 < ν) (hV : V.Countable) (hTo : Toff ≤ Tatt) (hx : Toff ≤ x₀)
    {t : ℝ} (ht : 0 ≤ t) : Toff ≤ refRet ν Toff Tatt x₀ (visitPulse ρ V) t :=
  A595Carried.expConv_lower_open hν ht hx _ (target_integrable hV _ _ _ _) fun u _ ↦ by
    have := mul_nonneg (sub_nonneg.mpr hTo)
      (show 0 ≤ visitPulse ρ V u by
        rcases visitPulse_mem ρ V u with h | h
        · rw [h]
        · rw [h]; exact zero_le_one)
    linarith

/-- **The gap recursion (23).** For consecutive visits `υ < υ'` (none strictly between), at
distance `d = υ' − υ ≥ ρ`, the surplus over `T_off` obeys `z' = e^{−νd}(z + Γ)` with
`Γ = (T_att − T_off)(e^{νρ} − 1)`. -/
theorem refRet_gap (hν : 0 < ν) (hρ : 0 < ρ) (hV : V.Countable)
    (hsep : ∀ υ ∈ V, ∀ υ' ∈ V, υ ≠ υ' → ρ ≤ |υ - υ'|) {υ υ' : ℝ} (hυ : υ ∈ V) (hυ' : υ' ∈ V)
    (hlt : υ < υ') (hnone : ∀ w ∈ V, w ∉ Ioo υ υ') :
    refRet ν Toff Tatt x₀ (visitPulse ρ V) υ' - Toff =
      Real.exp (-ν * (υ' - υ)) * (refRet ν Toff Tatt x₀ (visitPulse ρ V) υ - Toff +
        (Tatt - Toff) * (Real.exp (ν * ρ) - 1)) := by
  have hd : ρ ≤ υ' - υ := by
    have := hsep υ hυ υ' hυ' hlt.ne
    rwa [abs_sub_comm, abs_of_pos (by linarith)] at this
  have h1 := refRet_attended (ρ := ρ) (Toff := Toff) (Tatt := Tatt) (x₀ := x₀) hν hV hυ hρ.le
    le_rfl
  have h2 := refRet_off (ρ := ρ) (Toff := Toff) (Tatt := Tatt) (x₀ := x₀) (a := υ + ρ)
    (s := υ' - υ - ρ)
    hν hV (by linarith) (fun u hu ↦ by
      unfold visitPulse
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨w, hw, hwu, huw⟩
      by_cases hwυ : w = υ
      · subst hwυ; linarith [hu.1]
      · rcases lt_or_gt_of_ne hwυ with h | h
        · have := hsep w hw υ hυ (ne_of_lt h)
          rw [abs_sub_comm, abs_of_pos (by linarith)] at this
          linarith [hu.1]
        · exact hnone w hw ⟨h, by linarith [hu.2]⟩)
  have he : υ + ρ + (υ' - υ - ρ) = υ' := by ring
  rw [he, h1] at h2
  rw [h2]
  have hexp : Real.exp (-ν * (υ' - υ)) * Real.exp (ν * ρ) = Real.exp (-ν * (υ' - υ - ρ)) := by
    rw [← Real.exp_add]; ring_nf
  have hexp2 : Real.exp (-ν * (υ' - υ - ρ)) * Real.exp (-ν * ρ) = Real.exp (-ν * (υ' - υ)) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination (refRet ν Toff Tatt x₀ (visitPulse ρ V) υ - Tatt) * hexp2 -
    (Tatt - Toff) * hexp

/-- **The initial wait (24).** Before the first visit `υ₁` (no visit in `[0, υ₁)`), the surplus
decays from the entering one: `x̄(υ₁) − T_off = (x₀ − T_off)e^{−νυ₁}`. -/
theorem refRet_first (hν : 0 < ν) (hV : V.Countable) (hV0 : ∀ υ ∈ V, 0 ≤ υ)
    {υ₁ : ℝ} (h₁ : 0 ≤ υ₁) (hnone : ∀ w ∈ V, w ∉ Ico 0 υ₁) :
    refRet ν Toff Tatt x₀ (visitPulse ρ V) υ₁ - Toff = (x₀ - Toff) * Real.exp (-ν * υ₁) := by
  have h := refRet_off (ρ := ρ) (Toff := Toff) (Tatt := Tatt) (x₀ := x₀) (a := 0) (s := υ₁) hν hV
    h₁
    (fun u hu ↦ by
      unfold visitPulse
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨w, hw, hwu, -⟩
      exact hnone w hw ⟨hV0 w hw, by linarith [hu.2]⟩)
  rw [zero_add] at h
  rw [h]
  simp [refRet, expConv_zero]

end Visits

section Retention

variable {ν ρ Toff Tatt x₀ : ℝ} {V : Set ℝ}

/-- During a pulse the reference is at least the smaller of its value at the visit and `T_att`. -/
theorem refRet_on_ge (hν : 0 < ν) (hV : V.Countable) {υ t : ℝ} (hυ : υ ∈ V) (hυt : υ ≤ t)
    (htρ : t < υ + ρ) :
    min (refRet ν Toff Tatt x₀ (visitPulse ρ V) υ) Tatt ≤
      refRet ν Toff Tatt x₀ (visitPulse ρ V) t := by
  have h := refRet_attended (ρ := ρ) (Toff := Toff) (Tatt := Tatt) (x₀ := x₀) hν hV hυ
    (s := t - υ) (by linarith) (by linarith)
  rw [show υ + (t - υ) = t by ring] at h
  rw [h]
  have hle : -ν * (t - υ) ≤ 0 := by
    have := mul_nonneg hν.le (sub_nonneg.mpr hυt); linarith
  exact held_between (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hle)

/-- Off every pulse up to the next visit `w` (or the horizon), the reference only decays. -/
theorem refRet_off_ge (hν : 0 < ν) (hV : V.Countable) (hTo : Toff ≤ Tatt) (hx : Toff ≤ x₀)
    {t w : ℝ} (ht : 0 ≤ t) (htw : t ≤ w) (hoff : ∀ u ∈ Ioo t w, visitPulse ρ V u = 0) :
    refRet ν Toff Tatt x₀ (visitPulse ρ V) w ≤ refRet ν Toff Tatt x₀ (visitPulse ρ V) t := by
  have h := refRet_off (ρ := ρ) (Toff := Toff) (Tatt := Tatt) (x₀ := x₀) (a := t) (s := w - t)
    hν hV (by linarith) (fun u hu ↦ hoff u ⟨hu.1, by linarith [hu.2]⟩)
  rw [show t + (w - t) = w by ring] at h
  rw [h]
  have hge := refRet_ge_off (ρ := ρ) (V := V) (Tatt := Tatt) hν hV hTo hx ht (x₀ := x₀)
  have he : Real.exp (-ν * (w - t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg hν.le (sub_nonneg.mpr htw); linarith)
  have := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hge)
  linarith

/-- Visits inside a bounded window, at least `ρ` apart, are finitely many. -/
theorem separated_finite (hρ : 0 < ρ) (hsep : ∀ υ ∈ V, ∀ υ' ∈ V, υ ≠ υ' → ρ ≤ |υ - υ'|)
    (a b : ℝ) : {w ∈ V | a ≤ w ∧ w ≤ b}.Finite := by
  have hinj : Set.InjOn (fun υ ↦ ⌊υ / ρ⌋) {w ∈ V | a ≤ w ∧ w ≤ b} := by
    intro υ hυ υ' hυ' he
    by_contra hne
    have h := hsep υ hυ.1 υ' hυ'.1 hne
    have h1 := Int.floor_le (υ / ρ)
    have h2 := Int.lt_floor_add_one (υ / ρ)
    have h3 := Int.floor_le (υ' / ρ)
    have h4 := Int.lt_floor_add_one (υ' / ρ)
    simp only at he
    rw [he] at h1 h2
    have : |υ / ρ - υ' / ρ| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hρ, div_lt_one hρ] at this
    linarith
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Set.finite_Icc ⌊a / ρ⌋ ⌊b / ρ⌋).subset ?_
  rintro _ ⟨υ, ⟨-, hυa, hυb⟩, rfl⟩
  exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right hυa hρ.le),
    Int.floor_le_floor (div_le_div_of_nonneg_right hυb hρ.le)⟩

/-- **Retention is decided at the visits and the horizon (the endpoint test).** For visits at
least `ρ` apart at nonnegative times, `T_off ≤ x₀`, `T_off ≤ T_att` and `x_need ≤ T_att`, the
reference stays at or above `x_need` on `[0, H]` exactly when it does so at every visit up to
`H` and at `H`. -/
theorem refRet_retained_iff (hν : 0 < ν) (hρ : 0 < ρ)
    (hsep : ∀ υ ∈ V, ∀ υ' ∈ V, υ ≠ υ' → ρ ≤ |υ - υ'|) (hV0 : ∀ υ ∈ V, 0 ≤ υ)
    (hTo : Toff ≤ Tatt) (hx : Toff ≤ x₀)
    {xneed H : ℝ} (hneed : xneed ≤ Tatt) (hH : 0 ≤ H) :
    (∀ t ∈ Icc 0 H, xneed ≤ refRet ν Toff Tatt x₀ (visitPulse ρ V) t) ↔
      (∀ υ ∈ V, υ ∈ Icc 0 H → xneed ≤ refRet ν Toff Tatt x₀ (visitPulse ρ V) υ) ∧
        xneed ≤ refRet ν Toff Tatt x₀ (visitPulse ρ V) H := by
  have hV := separated_countable hρ hsep
  refine ⟨fun h ↦ ⟨fun υ _ hυ ↦ h υ hυ, h H ⟨hH, le_rfl⟩⟩, fun ⟨hvis, hend⟩ t ht ↦ ?_⟩
  by_cases hon : ∃ υ ∈ V, υ ≤ t ∧ t < υ + ρ
  · obtain ⟨υ, hυ, hυt, htρ⟩ := hon
    refine le_trans ?_ (refRet_on_ge hν hV hυ hυt htρ)
    have hυ0 : 0 ≤ υ := hV0 υ hυ
    exact le_min (hvis υ hυ ⟨hυ0, hυt.trans ht.2⟩) hneed
  · set W := {w ∈ V | t < w ∧ w ≤ H}
    have hfin : W.Finite := (separated_finite hρ hsep t H).subset fun w hw ↦ ⟨hw.1, hw.2.1.le,
      hw.2.2⟩
    have hoffto : ∀ w, t ≤ w → (∀ w' ∈ W, w ≤ w') → ∀ u ∈ Ioo t (min w H),
        visitPulse ρ V u = 0 := by
      intro w htw hmin u hu
      unfold visitPulse
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨w', hw', hw'u, huw'⟩
      by_cases hw't : w' ≤ t
      · exact hon ⟨w', hw', hw't, by linarith [hu.1]⟩
      · have := hmin w' ⟨hw', not_le.mp hw't, by linarith [hu.2, min_le_right w H]⟩
        linarith [hu.2, min_le_left w H]
    rcases W.eq_empty_or_nonempty with hW | hW
    · have h := refRet_off_ge (ρ := ρ) (V := V) (x₀ := x₀) hν hV hTo hx ht.1 ht.2
        (fun u hu ↦ hoffto H ht.2 (fun w' hw' ↦ by rw [hW] at hw'; exact absurd hw' id) u
          (by rwa [min_self]))
      exact hend.trans h
    · obtain ⟨w, hwW, hwmin⟩ := Set.exists_min_image W id hfin hW
      have h := refRet_off_ge (ρ := ρ) (V := V) (x₀ := x₀) hν hV hTo hx ht.1 hwW.2.1.le
        (fun u hu ↦ hoffto w hwW.2.1.le hwmin u ⟨hu.1, by
          rw [min_eq_left hwW.2.2]; exact hu.2⟩)
      exact (hvis w hwW.1 ⟨by linarith [ht.1, hwW.2.1], hwW.2.2⟩).trans h

/-- **The gap and initial-wait tests (23)–(24).** With `z_need > 0` and `z > 0`, a surplus `z`
decays over a gap `d` to `e^{−νd}z ≥ z_need` exactly when `d ≤ ν⁻¹ log(z/z_need)`. -/
theorem decay_test (hν : 0 < ν) {z zneed d : ℝ} (hz : 0 < z) (hneed : 0 < zneed) :
    zneed ≤ Real.exp (-ν * d) * z ↔ d ≤ ν⁻¹ * Real.log (z / zneed) := by
  rw [show zneed ≤ Real.exp (-ν * d) * z ↔ zneed / z ≤ Real.exp (-ν * d) from
      (div_le_iff₀ hz).symm, ← Real.log_le_iff_le_exp (div_pos hneed hz),
    Real.log_div hneed.ne' hz.ne', Real.log_div hz.ne' hneed.ne',
    show ν⁻¹ * (Real.log z - Real.log zneed) = (Real.log z - Real.log zneed) / ν by ring,
    le_div_iff₀ hν]
  constructor <;> intro h <;> linarith

end Retention

end
end MindFormal.A1043LongRunAttention
