/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.ScalarComparison

set_option linter.style.header false

namespace MindFormal

noncomputable section

open Set MeasureTheory

/-- The one-sided form of scalar upper comparison retains the signed
innovation error at the right endpoint. It can be reused after a cut
without charging the earlier error a second time. -/
theorem scalar_dissipative_upper_signed {H δ : ℝ} (hH : 0 ≤ H)
    (x y w v : C(HorizonTime H, ℝ)) (f g : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hg : IntervalIntegrable g volume 0 H)
    (hy0 : ∀ t, 0 ≤ y t)
    (hy : ∃ k : C(HorizonTime H, ℝ), Monotone k ∧ ∀ t,
      y t = y ⟨0, le_rfl, hH⟩ + (∫ s in (0 : ℝ)..(t : ℝ), g s) +
        (v t - v ⟨0, le_rfl, hH⟩) + k t)
    (T : HorizonTime H)
    (hstart : x ⟨0, le_rfl, hH⟩ - y ⟨0, le_rfl, hH⟩ ≤ δ)
    (hdriver : ∀ s, s ≤ T →
      -δ ≤ (w s - w ⟨0, le_rfl, hH⟩) - (v s - v ⟨0, le_rfl, hH⟩))
    (horder : ∀ s : HorizonTime H, s ≤ T → y s ≤ x s → f s ≤ g s) :
    x T - y T ≤ δ + ((w T - w ⟨0, le_rfl, hH⟩) - (v T - v ⟨0, le_rfl, hH⟩)) := by
  obtain ⟨kx, _, _, hflat, heqx⟩ := hx.regulator
  obtain ⟨ky, hmono, heqy⟩ := hy
  let n : C(HorizonTime H, ℝ) :=
    (w - ContinuousMap.const _ (w ⟨0, le_rfl, hH⟩)) -
      (v - ContinuousMap.const _ (v ⟨0, le_rfl, hH⟩))
  let d : C(HorizonTime H, ℝ) := x - y - n
  suffices hd : d T ≤ δ by
    change x T - y T - n T ≤ δ at hd
    change x T - y T ≤ δ + n T
    linarith
  by_contra h
  have hδd : δ < d T := lt_of_not_ge h
  let c := (δ + d T) / 2
  have hδc : δ < c := by dsimp [c]; linarith
  have hcT : c < d T := by dsimp [c]; linarith
  have hd0 : d ⟨0, le_rfl, hH⟩ ≤ δ := by simpa [d, n] using hstart
  obtain ⟨s, hs, he, hafter⟩ := scalar_last_contact hH d T (hd0.trans hδc.le) hcT
  have hxy (u : HorizonTime H) (hu : u ∈ Icc s T) : y u < x u := by
    have hd := hafter u hu
    have hn : -δ ≤ n u := hdriver u hu.2
    change c ≤ x u - y u - n u at hd
    linarith
  have hkx := hflat s T hs fun u hu ↦ (hy0 u).trans_lt (hxy u hu)
  have hky := hmono hs
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
      uIcc a b ⊆ uIcc 0 H := by
    simpa only [uIcc_of_le hab, uIcc_of_le hH] using Icc_subset_Icc ha hb
  have hfs := hx.integrable.mono_set (hsub le_rfl s.2.1 s.2.2)
  have hft := hx.integrable.mono_set (hsub s.2.1 hs T.2.2)
  have hgs := hg.mono_set (hsub le_rfl s.2.1 s.2.2)
  have hgt := hg.mono_set (hsub s.2.1 hs T.2.2)
  have hfadd := intervalIntegral.integral_add_adjacent_intervals hfs hft
  have hgadd := intervalIntegral.integral_add_adjacent_intervals hgs hgt
  have hint : (∫ u in (s : ℝ)..(T : ℝ), f u) ≤ ∫ u in (s : ℝ)..(T : ℝ), g u := by
    refine intervalIntegral.integral_mono_on hs hft hgt fun u hu ↦ ?_
    let z : HorizonTime H := ⟨u, s.2.1.trans hu.1, hu.2.trans T.2.2⟩
    exact horder z hu.2 (hxy z hu).le
  change x s - y s - ((w s - w ⟨0, le_rfl, hH⟩) -
    (v s - v ⟨0, le_rfl, hH⟩)) = c at he
  change c < x T - y T - ((w T - w ⟨0, le_rfl, hH⟩) -
    (v T - v ⟨0, le_rfl, hH⟩)) at hcT
  linarith [heqx s, heqx T, heqy s, heqy T]

end
end MindFormal
