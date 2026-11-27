import MindFormal.Tools.ScalarComparison
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open Set MeasureTheory

/-- The net regulator decreases relative to the comparison on a strict
positive excursion. This local geometric property is derived below from
separate lower and upper pushes; it is not an error/enclosure hypothesis. -/
def Restoring {H : ℝ} (x y kx ky : C(HorizonTime H, ℝ)) : Prop :=
  ∀ s t, s ≤ t → (∀ u ∈ Icc s t, y u < x u) → kx t - kx s ≤ ky t - ky s

/-- A deterministic barrier for two normal reflected equations. It works
with either, both, or neither face and with integrable switching drifts.
The proof uses last contact, so it asserts no stochastic restart. -/
theorem reflected_barrier {H b : ℝ} (hH : 0 ≤ H)
    (x y w v kx ky B : C(HorizonTime H, ℝ)) (f g q : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (hq : IntervalIntegrable q volume 0 H)
    (hex : ∀ t, x t = x ⟨0, le_rfl, hH⟩ + (∫ s in (0 : ℝ)..(t : ℝ), f s) +
      (w t - w ⟨0, le_rfl, hH⟩) + kx t)
    (hey : ∀ t, y t = y ⟨0, le_rfl, hH⟩ + (∫ s in (0 : ℝ)..(t : ℝ), g s) +
      (v t - v ⟨0, le_rfl, hH⟩) + ky t)
    (heB : ∀ t, B t = B ⟨0, le_rfl, hH⟩ + ∫ s in (0 : ℝ)..(t : ℝ), q s)
    (hB : ∀ t, 0 ≤ B t) (hreg : Restoring x y kx ky) (hb : 0 ≤ b)
    (hstart : x ⟨0, le_rfl, hH⟩ - y ⟨0, le_rfl, hH⟩ ≤ B ⟨0, le_rfl, hH⟩)
    (T : HorizonTime H)
    (hnoise : ∀ s, s ≤ T →
      |(w s - w ⟨0, le_rfl, hH⟩) - (v s - v ⟨0, le_rfl, hH⟩)| ≤ b)
    (horder : ∀ s : HorizonTime H, s ≤ T → y s + B s ≤ x s → f s ≤ g s + q s) :
    x T - y T ≤ B T + 2 * b := by
  let n : C(HorizonTime H, ℝ) :=
    (w - ContinuousMap.const _ (w ⟨0, le_rfl, hH⟩)) -
      (v - ContinuousMap.const _ (v ⟨0, le_rfl, hH⟩))
  let d : C(HorizonTime H, ℝ) := x - y - B - n
  have hd0 : d ⟨0, le_rfl, hH⟩ ≤ b := by
    change x _ - y _ - B _ - ((w _ - w _) - (v _ - v _)) ≤ b
    linarith
  have hdn (s : HorizonTime H) (hs : s ≤ T) : |n s| ≤ b := hnoise s hs
  have hd : d T ≤ b := by
    by_contra hn
    have hbt : b < d T := lt_of_not_ge hn
    let c := (b + d T) / 2
    have hbc : b < c := by dsimp [c]; linarith
    have hct : c < d T := by dsimp [c]; linarith
    obtain ⟨s,hs,he,ha⟩ := scalar_last_contact hH d T (hd0.trans hbc.le) hct
    have hxy (u : HorizonTime H) (hu : u ∈ Icc s T) : y u + B u < x u := by
      have hdu := ha u hu
      have hnu := (abs_le.mp (hdn u hu.2)).1
      change c ≤ x u - y u - B u - n u at hdu
      linarith
    have hk := hreg s T hs (fun u hu ↦ by have := hxy u hu; have := hB u; linarith)
    have sub (a b : HorizonTime H) : uIcc (a : ℝ) (b : ℝ) ⊆ uIcc 0 H := by
      rw [uIcc_of_le hH]
      exact uIcc_subset_Icc a.property b.property
    have hfs := hf.mono_set (sub ⟨0, le_rfl, hH⟩ s)
    have hft := hf.mono_set (sub s T)
    have hgs := hg.mono_set (sub ⟨0, le_rfl, hH⟩ s)
    have hgt := hg.mono_set (sub s T)
    have hqs := hq.mono_set (sub ⟨0, le_rfl, hH⟩ s)
    have hqt := hq.mono_set (sub s T)
    have hi : (∫ u in (s : ℝ)..(T : ℝ), f u) ≤
        (∫ u in (s : ℝ)..(T : ℝ), g u) + ∫ u in (s : ℝ)..(T : ℝ), q u := by
      rw [← intervalIntegral.integral_add hgt hqt]
      apply intervalIntegral.integral_mono_on hs hft (hgt.add hqt)
      intro u hu
      let u' : HorizonTime H := ⟨u,s.property.1.trans hu.1,hu.2.trans T.property.2⟩
      exact horder u' hu.2 (hxy u' hu).le
    have hfi := intervalIntegral.integral_add_adjacent_intervals hfs hft
    have hgi := intervalIntegral.integral_add_adjacent_intervals hgs hgt
    have hqi := intervalIntegral.integral_add_adjacent_intervals hqs hqt
    have hxs := hex s
    have hxt := hex T
    have hys := hey s
    have hyt := hey T
    have hBs := heB s
    have hBt := heB T
    change x s - y s - B s - ((w s - w ⟨0, le_rfl, hH⟩) -
      (v s - v ⟨0, le_rfl, hH⟩)) = c at he
    change c < x T - y T - B T - ((w T - w ⟨0, le_rfl, hH⟩) -
      (v T - v ⟨0, le_rfl, hH⟩)) at hct
    linarith
  have hn := (abs_le.mp (hdn T le_rfl)).2
  change x T - y T - B T - n T ≤ b at hd
  linarith

/-- Separate monotone normal pushes give precisely the restoring property
on positive excursions in a common declared range. -/
theorem restoring_of_normal {H : ℝ} (x y xp xm yp ym : C(HorizonTime H, ℝ))
    (hxm : Monotone xm) (hyp : Monotone yp)
    (hxf : ∀ s t, s ≤ t → (∀ u ∈ Icc s t, y u < x u) → xp s = xp t)
    (hyf : ∀ s t, s ≤ t → (∀ u ∈ Icc s t, y u < x u) → ym s = ym t) :
    Restoring x y (xp - xm) (yp - ym) := by
  intro s t hst he
  have hx := hxf s t hst he
  have hy := hyf s t hst he
  have hmx := hxm hst
  have hpy := hyp hst
  change xp t - xm t - (xp s - xm s) ≤ yp t - ym t - (yp s - ym s)
  linarith

end
end MindFormal.CalibrationTransfer
