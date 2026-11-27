/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.RestartedActivity
import MindFormal.Run.A1043LongRunAttention.SlopePaths
set_option linter.style.header false

/-! Paper 2, long-run attention, (5): on every complete run, a content's activity over a window
whose raw innovation stays within `δ` of the line `c·(r − a)` is enclosed by the two comparison
paths: from below (for `c ≥ 0`) by the reference with target `c/ν`, from above by the reference
with target `1 − g + c/ν` cut at zero, each up to `2δ`. All writers stay live: the comparison
reads the run's own moving target, which lies in `[0, 1 − g)`. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- **The sloped window.** -/
theorem slope_window (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a t c δ : ℝ} (ha : 0 ≤ a)
    (hat : a ≤ t) (hδ : 0 ≤ δ)
    (hξ : ∀ r ∈ Icc a t, |G.driver r.toNNReal (.inr (.inl i)) -
      G.driver a.toNNReal (.inr (.inl i)) - c * (r - a)| ≤ δ) :
    (0 ≤ c → referenceActivity G.data.activity.ν (c / G.data.activity.ν)
        (mindActivity (G.state a) i) (t - a) - 2 * δ ≤ mindActivity (G.state t) i) ∧
      mindActivity (G.state t) i ≤ max (referenceActivity G.data.activity.ν
        (1 - G.data.activity.g + c / G.data.activity.ν) (mindActivity (G.state a) i) (t - a)) 0 +
          2 * δ := by
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  let H : ℝ≥0 := ⟨t, ha.trans hat⟩
  let D := G.toFinite H
  let c₀ : HorizonTime (H : ℝ) := ⟨a, ha, hat⟩
  have hc : 0 ≤ (H : ℝ) - c₀ := sub_nonneg.mpr hat
  let x := pathCoordinate (D.response D.coupledHistory) (.inr (.inl i))
  let w := pathCoordinate D.driver (.inr (.inl i))
  let xx := shiftPath c₀ x
  let ww := shiftPath c₀ w
  let e : HorizonTime ((H : ℝ) - c₀) := ⟨t - a, hc, le_rfl⟩
  let o : HorizonTime ((H : ℝ) - c₀) := ⟨0, le_rfl, hc⟩
  have hzero : shiftTime c₀ o = c₀ := by apply Subtype.ext; exact add_zero _
  have hx (r : HorizonTime (H : ℝ)) : x r = mindActivity (G.state r) i :=
    G.window_activity H i r
  have hw (r : HorizonTime (H : ℝ)) :
      w r = G.driver (r : ℝ).toNNReal (.inr (.inl i)) := G.window_driver H i r
  have hbase := G.activity_window_dynamics H c₀ i
  have hx0 : xx o = mindActivity (G.state a) i := by
    change x (shiftTime c₀ o) = _
    rw [hzero, hx]
  have hxe : xx e = mindActivity (G.state t) i := by
    change x (shiftTime c₀ e) = _
    rw [hx]
    congr 2
    change a + (t - a) = t
    ring
  have hxx0 : 0 ≤ xx o := hbase.nonnegative o
  have hnoise (r : HorizonTime ((H : ℝ) - c₀)) :
      |(ww r - ww o) - c * (r : ℝ)| ≤ δ := by
    change |(w (shiftTime c₀ r) - w (shiftTime c₀ o)) - c * (r : ℝ)| ≤ δ
    rw [hzero, hw, hw]
    have hr := hξ (a + r) ⟨by linarith [r.property.1], by
      have hh : (r : ℝ) ≤ t - a := r.property.2
      change a + (r : ℝ) ≤ t
      linarith⟩
    have h1 : ((shiftTime c₀ r : HorizonTime (H : ℝ)) : ℝ) = a + r := rfl
    rw [h1]
    have h2 : (a + (r : ℝ)) - a = r := by ring
    rw [h2] at hr
    exact hr
  have hline (r : HorizonTime ((H : ℝ) - c₀)) :
      linePath (H := (H : ℝ) - c₀) c r - linePath (H := (H : ℝ) - c₀) c o = c * (r : ℝ) := by
    simp [linePath, o]
  refine ⟨fun hc0 ↦ ?_, ?_⟩
  · have hlow := lower_dynamics (ν := ν) hc hν hc0 hxx0
    have hcmp := scalar_dissipative_comparison hc (refPath ν (c / ν) (xx o)) xx (linePath c) ww
      _ _ hlow hbase e hδ (by
        change referenceActivity ν (c / ν) (xx o) 0 - xx o ≤ δ
        rw [referenceActivity_zero]; linarith) (by
        intro s _
        rw [hline, abs_sub_comm]
        exact hnoise s) (by
        intro s _ hle
        change -ν * referenceActivity ν (c / ν) (xx o) s ≤
          ν * (G.target i (c₀ + s) - xx.IccExtend hc s)
        rw [show xx.IccExtend hc s = xx s from Set.IccExtend_val hc xx s]
        have hT := (G.target_bounds i (c₀ + s)).1
        change xx s ≤ referenceActivity ν (c / ν) (xx o) s at hle
        nlinarith)
    change referenceActivity ν (c / ν) (xx o) (t - a) - xx e ≤ 2 * δ at hcmp
    rw [hx0, hxe] at hcmp
    linarith
  · obtain ⟨k, hk, hkeq⟩ := cap_upper (H := (H : ℝ) - c₀) (c := c) (Tp := 1 - G.data.activity.g)
      hc hν hxx0
    have hcmp := scalar_dissipative_upper_comparison hc xx
      (capPath ν (1 - G.data.activity.g + c / ν) (xx o)) ww (linePath c) _
      (fun s ↦ ν * (1 - G.data.activity.g -
        max (referenceActivity ν (1 - G.data.activity.g + c / ν) (xx o) s) 0)) hbase
      ((continuous_const.mul (continuous_const.sub
        ((reference_continuous _ _ _).max continuous_const))).intervalIntegrable _ _)
      (fun s ↦ le_max_right _ _) ⟨k, hk, hkeq⟩ e hδ (by
        change xx o - max (referenceActivity ν _ (xx o) 0) 0 ≤ δ
        rw [referenceActivity_zero, max_eq_left hxx0]; linarith) (by
        intro s _
        rw [hline]
        exact hnoise s) (by
        intro s _ hle
        change ν * (G.target i (c₀ + s) - xx.IccExtend hc s) ≤
          ν * (1 - G.data.activity.g -
            max (referenceActivity ν (1 - G.data.activity.g + c / ν) (xx o) s) 0)
        rw [show xx.IccExtend hc s = xx s from Set.IccExtend_val hc xx s]
        have hT := (G.target_bounds i (c₀ + s)).2
        change max (referenceActivity ν _ (xx o) s) 0 ≤ xx s at hle
        nlinarith)
    change xx e - max (referenceActivity ν _ (xx o) (t - a)) 0 ≤ 2 * δ at hcmp
    rw [hx0, hxe] at hcmp
    linarith

end
end MindFormal.A1043LongRunAttention
