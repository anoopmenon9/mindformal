import MindFormal.Tools.A641Awareness.ScalarEnclosure
import MindFormal.Tools.ScalarRestart
import MindFormal.Tools.A640SharedReports.Recruitment
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory

/-- A fresh increment cap on a window costs twice that cap in activity.
The equation, innovation and entry state are the original ones shifted
to the window; no physical state is reset. -/
theorem centered_window_enclosure {H ν b lo hi : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (x w : C(HorizonTime H, ℝ)) (f T : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f)
    (hf : ∀ s : HorizonTime H, f s = ν * (T s - x s))
    (hb : 0 ≤ b) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (c t : HorizonTime H) (hct : c ≤ t)
    (hT : ∀ s : HorizonTime H, s ∈ Icc c t → lo ≤ T s ∧ T s ≤ hi)
    (hw : ∀ s : HorizonTime H, s ∈ Icc c t → |w s - w c| ≤ b) :
    expConv ν (x c) (fun _ ↦ lo) ((t : ℝ) - c) - 2 * b ≤ x t ∧
      x t ≤ expConv ν (x c) (fun _ ↦ hi) ((t : ℝ) - c) + 2 * b := by
  let hW := sub_nonneg.mpr c.property.2
  let e : HorizonTime (H - c) := ⟨(t : ℝ) - c, sub_nonneg.mpr hct,
    sub_le_sub_right t.property.2 c⟩
  let o : HorizonTime (H - c) := ⟨0, le_rfl, hW⟩
  have hz : shiftTime c o = c := by apply Subtype.ext; exact add_zero _
  have he : shiftTime c e = t := by apply Subtype.ext; dsimp [e, shiftTime]; ring
  have hmem (s : HorizonTime (H - c)) (hs : s ≤ e) : shiftTime c s ∈ Icc c t := by
    constructor
    · change (c : ℝ) ≤ c + s
      linarith [s.property.1]
    · change (c : ℝ) + s ≤ t
      have hse : (s : ℝ) ≤ (t : ℝ) - c := hs
      linarith
  obtain ⟨xl, hxl, hDl⟩ := A641Awareness.reference_dynamics hW hν (hx.nonnegative c)
    (fun _ ↦ lo) intervalIntegrable_const (fun _ _ ↦ hlo)
  obtain ⟨xu, hxu, hDu⟩ := A641Awareness.reference_dynamics hW hν (hx.nonnegative c)
    (fun _ ↦ hi) intervalIntegrable_const (fun _ _ ↦ hhi)
  have hh := A641Awareness.ordered_scalar_enclosure hW hν.le
    (shiftPath c x) xl xu (shiftPath c w) (fun s ↦ f ((c : ℝ) + s))
    (fun s ↦ ν * (lo - expConv ν (x c) (fun _ ↦ lo) s))
    (fun s ↦ ν * (hi - expConv ν (x c) (fun _ ↦ hi) s))
    (fun s ↦ T ((c : ℝ) + s)) (fun _ ↦ lo) (fun _ ↦ hi)
    (hx.shift c) hDl hDu (fun s ↦ hf (shiftTime c s))
    (fun s ↦ by rw [hxl]) (fun s ↦ by rw [hxu])
    (by
      simp only [hxl, hxu, expConv_zero]
      change x c ≤ x (shiftTime c o) ∧ x (shiftTime c o) ≤ x c
      rw [hz]
      exact ⟨le_rfl, le_rfl⟩)
    hb e (fun s hs ↦ hT (shiftTime c s) (hmem s hs)) (by
      intro s hs
      change |w (shiftTime c s) - w (shiftTime c o)| ≤ b
      rw [hz]
      exact hw (shiftTime c s) (hmem s hs))
  rw [hxl, hxu] at hh
  change _ ≤ x (shiftTime c e) ∧ x (shiftTime c e) ≤ _ at hh
  rw [he] at hh
  exact hh

/-- One-sided window comparison needs only the lower target envelope;
the actual target may be any integrable nonnegative history. -/
theorem centered_window_lower {H ν b lo : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (x w : C(HorizonTime H, ℝ)) (f T : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f)
    (hf : ∀ s : HorizonTime H, f s = ν * (T s - x s))
    (hb : 0 ≤ b) (hlo : 0 ≤ lo)
    (c t : HorizonTime H) (hct : c ≤ t)
    (hT : ∀ s : HorizonTime H, s ∈ Icc c t → lo ≤ T s)
    (hw : ∀ s : HorizonTime H, s ∈ Icc c t → |w s - w c| ≤ b) :
    expConv ν (x c) (fun _ ↦ lo) ((t : ℝ) - c) - 2 * b ≤ x t := by
  let hW := sub_nonneg.mpr c.property.2
  let e : HorizonTime (H - c) := ⟨(t : ℝ) - c, sub_nonneg.mpr hct,
    sub_le_sub_right t.property.2 c⟩
  let o : HorizonTime (H - c) := ⟨0, le_rfl, hW⟩
  have hz : shiftTime c o = c := by apply Subtype.ext; exact add_zero _
  have he : shiftTime c e = t := by apply Subtype.ext; dsimp [e, shiftTime]; ring
  have hmem (s : HorizonTime (H - c)) (hs : s ≤ e) : shiftTime c s ∈ Icc c t := by
    constructor
    · change (c : ℝ) ≤ c + s
      linarith [s.property.1]
    · change (c : ℝ) + s ≤ t
      have hse : (s : ℝ) ≤ (t : ℝ) - c := hs
      linarith
  obtain ⟨r, hr, hD⟩ := A641Awareness.reference_dynamics hW hν (hx.nonnegative c)
    (fun _ ↦ lo) intervalIntegrable_const (fun _ _ ↦ hlo)
  have hh := scalar_dissipative_comparison hW r (shiftPath c x) 0 (shiftPath c w)
    (fun s ↦ ν * (lo - expConv ν (x c) (fun _ ↦ lo) s))
    (fun s ↦ f ((c : ℝ) + s)) hD (hx.shift c) e hb (by
      rw [hr, expConv_zero]
      change x c - x (shiftTime c o) ≤ b
      rw [hz, sub_self]
      exact hb) (by
      intro s hs
      simp only [ContinuousMap.zero_apply, sub_self, zero_sub, abs_neg]
      change |w (shiftTime c s) - w (shiftTime c o)| ≤ b
      rw [hz]
      exact hw (shiftTime c s) (hmem s hs)) (by
      intro s hs hxs
      rw [show f ((c : ℝ) + s) = ν * (T ((c : ℝ) + s) - shiftPath c x s)
        from hf (shiftTime c s)]
      rw [hr] at hxs
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub (hT (shiftTime c s) (hmem s hs)) hxs) hν.le)
  rw [hr] at hh
  change _ - x (shiftTime c e) ≤ _ at hh
  rw [he] at hh
  change expConv ν (x c) (fun _ ↦ lo) ((t : ℝ) - c) - x t ≤ 2 * b at hh
  linarith

/-- Once the actual path reaches the guard, a fresh centered increment
cap keeps it high through the deadline. The positive target only helps. -/
theorem guard_keeps_high {H ν d guard need : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (hd : 0 ≤ d) (hg : 0 ≤ guard)
    (x w : C(HorizonTime H, ℝ)) (f T : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f)
    (hf : ∀ s : HorizonTime H, f s = ν * (T s - x s))
    (c t : HorizonTime H) (hct : c ≤ t) (hxc : guard ≤ x c)
    (hmargin : need + d ≤ guard * Real.exp (-ν * H))
    (hT : ∀ s : HorizonTime H, s ∈ Icc c t → 0 ≤ T s)
    (hw : ∀ s : HorizonTime H, s ∈ Icc c t → |w s - w c| ≤ d / 2) :
    need ≤ x t := by
  have hl := centered_window_lower hH hν x w f T hx hf
    (by positivity : 0 ≤ d / 2) le_rfl c t hct hT hw
  rw [A640SharedReports.expConv_constant hν, mul_zero, add_zero] at hl
  have he : Real.exp (-ν * H) ≤ Real.exp (-ν * ((t : ℝ) - c)) := by
    apply Real.exp_le_exp.mpr
    have ht := t.property.2
    have hc := c.property.1
    nlinarith
  have hp := mul_le_mul he hxc hg (Real.exp_pos _).le
  nlinarith

end
end MindFormal.A699Shared
