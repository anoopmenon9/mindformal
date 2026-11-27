/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1029AttentionTiming.Representation
import MindFormal.Run.A1029AttentionTiming.Clock
import MindFormal.Tools.LoadedBrownian
set_option linter.style.header false

/-! Paper 2, attention timing, §2: the constant-target reference crossing clock (6) and the
original-noise margins on the actual run, (7) with its qualification, release and start
branches, and the excursion probability of the original innovations. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

section Reference

/-- A solution of I's held-target reference equation is the reference curve. -/
theorem reference_unique {ν c : ℝ} {x : ℝ → ℝ} (hx : ReferenceEquation ν c x) (t : ℝ) :
    x t = referenceActivity ν c (x 0) t := by
  have hd : ∀ s, HasDerivAt (fun s ↦ (x s - c) * Real.exp (ν * s)) 0 s := by
    intro s
    have he : HasDerivAt (fun s ↦ Real.exp (ν * s)) (Real.exp (ν * s) * ν) s := by
      simpa using ((hasDerivAt_id s).const_mul ν).exp
    have h1 : HasDerivAt (fun s ↦ (x s - c) * Real.exp (ν * s))
        (ν * (c - x s) * Real.exp (ν * s) + (x s - c) * (Real.exp (ν * s) * ν)) s :=
      ((hx s).sub_const c).mul he
    convert h1 using 1
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, mul_one] at hconst
  unfold referenceActivity
  have he : Real.exp (ν * t) * Real.exp (-ν * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have : x t - c = (x 0 - c) * Real.exp (-ν * t) := by
    calc x t - c = (x t - c) * Real.exp (ν * t) * Real.exp (-ν * t) := by
          rw [mul_assoc, he, mul_one]
      _ = _ := by rw [hconst]
  linarith

/-- **(6).** Two constant-target reference curves differ by `(d₀ + d_T)e^{−νt} − d_T`, with
`d₀ = x_i(0) − x_j(0)` and `d_T = T_j − T_i`. -/
theorem reference_difference {ν Ti Tj : ℝ} {xi xj : ℝ → ℝ} (hi : ReferenceEquation ν Ti xi)
    (hj : ReferenceEquation ν Tj xj) (t : ℝ) :
    xi t - xj t = (xi 0 - xj 0 + (Tj - Ti)) * Real.exp (-ν * t) - (Tj - Ti) := by
  rw [reference_unique hi t, reference_unique hj t]
  unfold referenceActivity
  ring

/-- **(6), the crossing clock.** With `d₀ > 0` and `d_T > 0` the advantage is positive before
`t* = ν⁻¹ log(1 + d₀/d_T)`, zero at `t*`, negative after. -/
theorem reference_crossing {ν Ti Tj : ℝ} (hν : 0 < ν) {xi xj : ℝ → ℝ}
    (hi : ReferenceEquation ν Ti xi) (hj : ReferenceEquation ν Tj xj)
    (hd0 : 0 < xi 0 - xj 0) (hdT : 0 < Tj - Ti) (t : ℝ) :
    (0 < xi t - xj t ↔ t < ν⁻¹ * Real.log (1 + (xi 0 - xj 0) / (Tj - Ti))) ∧
      (xi t - xj t = 0 ↔ t = ν⁻¹ * Real.log (1 + (xi 0 - xj 0) / (Tj - Ti))) := by
  set d0 := xi 0 - xj 0
  set dT := Tj - Ti
  have hD := reference_difference hi hj t
  set ts := ν⁻¹ * Real.log (1 + d0 / dT)
  have hratio : 0 < 1 + d0 / dT := by positivity
  have hkey : (d0 + dT) * Real.exp (-ν * t) - dT = dT * (Real.exp (ν * (ts - t)) - 1) := by
    have hts : ν * ts = Real.log (1 + d0 / dT) := by
      simp only [ts]; rw [← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul]
    have he : Real.exp (ν * (ts - t)) = (1 + d0 / dT) * Real.exp (-ν * t) := by
      rw [show ν * (ts - t) = ν * ts + -ν * t by ring, Real.exp_add, hts, Real.exp_log hratio]
    rw [he]
    field_simp
    ring
  rw [hD, hkey]
  constructor
  · constructor
    · intro h
      have h1 : 0 < Real.exp (ν * (ts - t)) - 1 := by
        by_contra hn; push Not at hn; nlinarith
      have : 0 < ν * (ts - t) := by
        by_contra hn; push Not at hn
        have := Real.exp_le_one_iff.mpr hn; linarith
      nlinarith
    · intro h
      have : 1 < Real.exp (ν * (ts - t)) := Real.one_lt_exp_iff.mpr (by nlinarith)
      nlinarith
  · constructor
    · intro h
      have h1 : Real.exp (ν * (ts - t)) = 1 := by
        rcases mul_eq_zero.mp h with h | h
        · linarith
        · linarith
      have := Real.exp_eq_one_iff (ν * (ts - t)) |>.mp h1
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    · intro h
      rw [h, sub_self, mul_zero, Real.exp_zero, sub_self, mul_zero]

/-- (6) with `T_i ≥ T_j`: an initially positive advantage never changes sign at finite time. -/
theorem reference_no_crossing {ν Ti Tj : ℝ} {xi xj : ℝ → ℝ}
    (hi : ReferenceEquation ν Ti xi) (hj : ReferenceEquation ν Tj xj)
    (hd0 : 0 < xi 0 - xj 0) (hdT : Tj - Ti ≤ 0) (t : ℝ) (ht : 0 ≤ t) (hν : 0 ≤ ν) :
    0 < xi t - xj t := by
  rw [reference_difference hi hj t]
  have he : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp := Real.exp_pos (-ν * t)
  nlinarith

/-- **(6), the release and start branches.** For a refractory period `ρ > 0` and every release
index `m ≥ 1`: the rival is strictly ahead at `mρ` exactly when `m ≥ max(1, ⌊t*/ρ⌋ + 1)` (the
first losing release when the tie favours the incumbent), and at least level exactly when
`m ≥ max(1, ⌈t*/ρ⌉)` (when the tie favours the rival). -/
theorem reference_release {ν Ti Tj ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) {xi xj : ℝ → ℝ}
    (hi : ReferenceEquation ν Ti xi) (hj : ReferenceEquation ν Tj xj)
    (hd0 : 0 < xi 0 - xj 0) (hdT : 0 < Tj - Ti) {m : ℕ} (hm : 1 ≤ m) :
    (xi (m * ρ) < xj (m * ρ) ↔
        max 1 (⌊ν⁻¹ * Real.log (1 + (xi 0 - xj 0) / (Tj - Ti)) / ρ⌋₊ + 1) ≤ m) ∧
      (xi (m * ρ) ≤ xj (m * ρ) ↔
        max 1 ⌈ν⁻¹ * Real.log (1 + (xi 0 - xj 0) / (Tj - Ti)) / ρ⌉₊ ≤ m) := by
  set ts := ν⁻¹ * Real.log (1 + (xi 0 - xj 0) / (Tj - Ti))
  have hts : 0 < ts := by
    have : 0 < Real.log (1 + (xi 0 - xj 0) / (Tj - Ti)) :=
      Real.log_pos (by have := div_pos hd0 hdT; linarith)
    positivity
  have hc := reference_crossing hν hi hj hd0 hdT (m * ρ)
  have hq : 0 ≤ ts / ρ := (div_pos hts hρ).le
  constructor
  · rw [max_le_iff, and_iff_right hm, Nat.add_one_le_iff, Nat.floor_lt hq, div_lt_iff₀ hρ]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      rcases eq_or_lt_of_le hn with he | hlt
      · have := hc.2.mpr he; linarith
      · have := hc.1.mpr hlt; linarith
    · intro h
      by_contra hn
      push Not at hn
      rcases eq_or_lt_of_le hn with he | hlt
      · have := hc.2.mp (by linarith); linarith
      · have := hc.1.mp (by linarith); linarith
  · rw [max_le_iff, and_iff_right hm, Nat.ceil_le, div_le_iff₀ hρ]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      have := hc.1.mpr hn; linarith
    · intro h
      by_contra hn
      push Not at hn
      have := hc.1.mp (by linarith); linarith

end Reference

section Run

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The exponential averages of two targets: with `T_j − T_i ≥ d_T` after the origin,
`F_i − F_j ≤ (d₀ + d_T)e^{−νr} − d_T`. -/
theorem targetAvg_gap (G : PhysicalGlobalData N n T Λ) {i j : Fin N} {a r dT : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hT : ∀ u ∈ Icc 0 r, dT ≤ G.target j (a + u) - G.target i (a + u)) :
    targetAvg G i a r - targetAvg G j a r ≤
      (mindActivity (G.state a) i - mindActivity (G.state a) j + dT) *
        Real.exp (-G.data.activity.ν * r) - dT := by
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  have hTi := shifted_target_integrable G i ha hr
  have hTj := shifted_target_integrable G j ha hr
  unfold targetAvg
  rw [expConv_eq, expConv_eq]
  have hci : IntervalIntegrable (fun w ↦ Real.exp (-ν * (r - w)) * G.target i (a + w)) volume 0 r :=
    hTi.continuousOn_mul (by fun_prop)
  have hcj : IntervalIntegrable (fun w ↦ Real.exp (-ν * (r - w)) * G.target j (a + w)) volume 0 r :=
    hTj.continuousOn_mul (by fun_prop)
  have hint : (∫ w in (0 : ℝ)..r, Real.exp (-ν * (r - w)) * G.target i (a + w)) -
      ∫ w in (0 : ℝ)..r, Real.exp (-ν * (r - w)) * G.target j (a + w) ≤
      ∫ w in (0 : ℝ)..r, Real.exp (-ν * (r - w)) * (-dT) := by
    rw [← intervalIntegral.integral_sub hci hcj]
    apply intervalIntegral.integral_mono_on hr (hci.sub hcj)
      ((by fun_prop : Continuous fun w ↦ Real.exp (-ν * (r - w)) * (-dT)).intervalIntegrable _ _)
    intro w hw
    have := hT w hw
    have hp := Real.exp_pos (-ν * (r - w))
    nlinarith
  have hexp : ν * ∫ w in (0 : ℝ)..r, Real.exp (-ν * (r - w)) * (-dT) =
      -dT * (1 - Real.exp (-ν * r)) := by
    rw [intervalIntegral.integral_mul_const]
    have hd : ∀ u ∈ uIcc 0 r, HasDerivAt (fun u ↦ Real.exp (-ν * (r - u)) / ν)
        (Real.exp (-ν * (r - u))) u := by
      intro u _
      have h1 : HasDerivAt (fun u ↦ -ν * (r - u)) ν u := by
        simpa using ((hasDerivAt_id u).const_sub r).const_mul (-ν)
      have := h1.exp.div_const ν
      rwa [mul_div_assoc, div_self hν.ne', mul_one] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u ↦ Real.exp (-ν * (r - u))).intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    field_simp
    try ring
  have := mul_le_mul_of_nonneg_left hint hν.le
  rw [hexp] at this
  nlinarith

/-- **(7), mixed-sign form.** With raw innovation excursions `h_i, h_j` on the window,
`x_i − x_j ≤ F_i − F_j + 4h_i + 2h_j` on the actual run. -/
theorem actual_gap_general (G : PhysicalGlobalData N n T Λ) {i j : Fin N} {a r hi hj : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hhi : ∀ u ∈ Icc 0 r, |innov G i a u| ≤ hi)
    (hhj : ∀ u ∈ Icc 0 r, |innov G j a u| ≤ hj) :
    mindActivity (G.state (a + r)) i - mindActivity (G.state (a + r)) j ≤
      targetAvg G i a r - targetAvg G j a r + (4 * hi + 2 * hj) := by
  have h1 := (window_envelope G i ha hr hhi).2
  have h2 := (window_envelope G j ha hr hhj).1
  have h3 := le_max_left (targetAvg G j a r - 2 * hj) 0
  linarith

/-- **(7).** If the complete targets keep `T_j − T_i ≥ d_T` after the origin, then on the actual
run `x_i − x_j ≤ (d₀ + d_T)e^{−νr} − d_T + ε_{ij}`, with `ε_{ij} = 4h_i + 2h_j`. -/
theorem actual_gap (G : PhysicalGlobalData N n T Λ) {i j : Fin N} {a r hi hj dT : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hT : ∀ u ∈ Icc 0 r, dT ≤ G.target j (a + u) - G.target i (a + u))
    (hhi : ∀ u ∈ Icc 0 r, |innov G i a u| ≤ hi) (hhj : ∀ u ∈ Icc 0 r, |innov G j a u| ≤ hj) :
    mindActivity (G.state (a + r)) i - mindActivity (G.state (a + r)) j ≤
      (mindActivity (G.state a) i - mindActivity (G.state a) j + dT) *
        Real.exp (-G.data.activity.ν * r) - dT + (4 * hi + 2 * hj) := by
  have := actual_gap_general G ha hr hhi hhj
  have := targetAvg_gap G ha hr hT
  linarith

/-- **(7), the crossing certificate.** When `d_T > ε_{ij}`, every tested time strictly later
than `ν⁻¹ log[(d₀ + d_T)/(d_T − ε_{ij})]` has `x_j > x_i` on the actual run. -/
theorem actual_crossing (G : PhysicalGlobalData N n T Λ) {i j : Fin N} {a r hi hj dT : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hT : ∀ u ∈ Icc 0 r, dT ≤ G.target j (a + u) - G.target i (a + u))
    (hhi : ∀ u ∈ Icc 0 r, |innov G i a u| ≤ hi) (hhj : ∀ u ∈ Icc 0 r, |innov G j a u| ≤ hj)
    (hε : 4 * hi + 2 * hj < dT)
    (hd : 0 < mindActivity (G.state a) i - mindActivity (G.state a) j + dT)
    (hlog : G.data.activity.ν⁻¹ * Real.log ((mindActivity (G.state a) i -
      mindActivity (G.state a) j + dT) / (dT - (4 * hi + 2 * hj))) < r) :
    mindActivity (G.state (a + r)) i < mindActivity (G.state (a + r)) j := by
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  have hg := actual_gap G ha hr hT hhi hhj
  set D := mindActivity (G.state a) i - mindActivity (G.state a) j + dT
  have hpos : 0 < dT - (4 * hi + 2 * hj) := by linarith
  have h1 : Real.log (D / (dT - (4 * hi + 2 * hj))) < ν * r := by
    have := mul_lt_mul_of_pos_left hlog hν
    rwa [← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul] at this
  have h2 : D / (dT - (4 * hi + 2 * hj)) < Real.exp (ν * r) := by
    rw [← Real.exp_log (div_pos hd hpos)]; exact Real.exp_lt_exp.mpr h1
  rw [div_lt_iff₀ hpos] at h2
  have he : Real.exp (-ν * r) * Real.exp (ν * r) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hep := Real.exp_pos (-ν * r)
  have h3 : D * Real.exp (-ν * r) < dT - (4 * hi + 2 * hj) := by
    have := mul_lt_mul_of_pos_left h2 hep
    rw [← mul_assoc, he, one_mul] at this
    linarith [mul_comm D (Real.exp (-ν * r))]
  linarith

/-- **(7), the qualification branch.** With the activity read `Y = x`, a rival strictly ahead
whose (5)-lower bound clears both bars beats the incumbent: the incumbent is not the qualifying
winner there (whether the rival or a third content wins). -/
theorem incumbent_loses (G : PhysicalGlobalData N n T Λ)
    (hY : ∀ z, G.reads.attention z = z.val.1) {i j : Fin N} {s : ℝ}
    (hji : mindActivity (G.state s) i < mindActivity (G.state s) j)
    (hα : G.reads.awarenessBar ≤ mindActivity (G.state s) j)
    (hι : G.reads.attentionBar ≤ mindActivity (G.state s) j) :
    ¬ NativeWinner (focusGuard G s) (focusScore G s) i := by
  rintro ⟨-, hmax, -⟩
  have hq : 0 ≤ focusGuard G s j := by
    rw [focusGuard, focus_guard, hY]
    exact le_min (sub_nonneg.mpr hα) (sub_nonneg.mpr hι)
  have := hmax j hq
  rw [focusScore, focus_score, focus_score, hY, hY] at this
  exact absurd this (not_le.mpr hji)

/-- **(7), the release branch.** A tested release `t + mρ` at which `i` is not the qualifying
winner bounds the native dwell count after a selection of `i` at `t`: `N ≤ m`. -/
theorem dwell_le_of_loss (G : PhysicalGlobalData N n T Λ) {t : ℝ} {i : Fin N} {m : ℕ}
    (hm : 1 ≤ m) (hl : ¬ releaseWins G t i m) : dwellCount G t i ≤ m := by
  rcases dwellCount_spec G t i with ⟨_, hw⟩ | ⟨M, hM, -, -, hw⟩
  · exact absurd (hw m hm) hl
  · rw [hM, Nat.cast_le]
    by_contra hn
    exact hl (hw m hm (lt_of_not_ge hn))

/-- The first release grid point strictly after a time `t_c ≥ 0` is at most `ρ` later. -/
theorem first_grid {tc ρ : ℝ} (htc : 0 ≤ tc) (hρ : 0 < ρ) :
    1 ≤ ⌊tc / ρ⌋₊ + 1 ∧ tc < ((⌊tc / ρ⌋₊ + 1 : ℕ) : ℝ) * ρ ∧
      ((⌊tc / ρ⌋₊ + 1 : ℕ) : ℝ) * ρ ≤ tc + ρ := by
  have hq : 0 ≤ tc / ρ := div_nonneg htc hρ.le
  refine ⟨Nat.le_add_left 1 _, ?_, ?_⟩
  · have := Nat.lt_floor_add_one (tc / ρ)
    push_cast
    rw [div_lt_iff₀ hρ] at this
    linarith
  · have := Nat.floor_le hq
    push_cast
    rw [le_div_iff₀ hρ] at this
    nlinarith

/-- **(7), the survival certificate.** With the activity read `Y = x`: if at every release
`t + ℓρ`, `1 ≤ ℓ ≤ m`, the incumbent's lower activity clears both bars and exceeds every rival's
upper activity, then `i` is reselected through release `m`: `m < N`. -/
theorem survival_certificate (G : PhysicalGlobalData N n T Λ)
    (hY : ∀ z, G.reads.attention z = z.val.1) {t : ℝ} {i : Fin N} {m : ℕ}
    (lo : ℕ → ℝ) (hi : Fin N → ℕ → ℝ)
    (hlo : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → lo ℓ ≤ mindActivity (G.state (t + ℓ * G.pause true)) i)
    (hhi : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → ∀ j, j ≠ i →
      mindActivity (G.state (t + ℓ * G.pause true)) j ≤ hi j ℓ)
    (hbar : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → max G.reads.awarenessBar G.reads.attentionBar < lo ℓ)
    (hgap : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → ∀ j, j ≠ i → hi j ℓ < lo ℓ) :
    (m : ℕ∞) < dwellCount G t i := by
  have hwin : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → releaseWins G t i ℓ := by
    intro ℓ h1 h2
    have hx := hlo ℓ h1 h2
    have hb := hbar ℓ h1 h2
    have hα := le_max_left G.reads.awarenessBar G.reads.attentionBar
    have hι := le_max_right G.reads.awarenessBar G.reads.attentionBar
    have hx1 : lo ℓ ≤ mindActivity (G.realPath (t + ℓ * G.pause true)).val i := hx
    have hx2 : lo ℓ ≤ (physicalReadState i (G.realPath (t + ℓ * G.pause true))).val.1 := hx
    refine ⟨?_, fun j _ ↦ ?_, fun j _ he ↦ ?_⟩
    · rw [focusGuard, focus_guard, hY]
      exact le_min (sub_nonneg.mpr (by linarith)) (sub_nonneg.mpr (by linarith))
    · rw [focusScore, focus_score, focus_score, hY, hY]
      by_cases hj : j = i
      · rw [hj]
      · exact ((hhi ℓ h1 h2 j hj).trans (hgap ℓ h1 h2 j hj).le).trans hx
    · by_cases hj : j = i
      · rw [hj]
      · rw [focusScore, focus_score, focus_score, hY, hY] at he
        have := (hhi ℓ h1 h2 j hj).trans_lt ((hgap ℓ h1 h2 j hj).trans_le hx)
        exact absurd he (ne_of_lt this)
  rcases dwellCount_spec G t i with ⟨h, -⟩ | ⟨M, hM, hM1, hf, -⟩
  · rw [h]; exact ENat.natCast_lt_top m
  · rw [hM, Nat.cast_lt]
    by_contra hn
    exact hf (hwin M hM1 (not_lt.mp hn))

/-- **(7), assembled.** From a native selection of `i` at `t`, with the activity read `Y = x`:
if the complete targets keep `T_j − T_i ≥ d_T` through the tested release `t + mρ`, the raw
excursions are `h_i, h_j`, `d_T > 4h_i + 2h_j`, the release is later than
`ν⁻¹ log[(d₀ + d_T)/(d_T − 4h_i − 2h_j)]`, and (5)'s lower bound for `j` clears both bars there,
then `i` has lost by that release: its native dwell count is at most `m`. -/
theorem release_loss (G : PhysicalGlobalData N n T Λ) (hY : ∀ z, G.reads.attention z = z.val.1)
    {i j : Fin N} {t hi hj dT : ℝ} {m : ℕ} (ht : 0 ≤ t) (hm : 1 ≤ m)
    (hT : ∀ u ∈ Icc 0 (m * G.pause true), dT ≤ G.target j (t + u) - G.target i (t + u))
    (hhi : ∀ u ∈ Icc 0 (m * G.pause true), |innov G i t u| ≤ hi)
    (hhj : ∀ u ∈ Icc 0 (m * G.pause true), |innov G j t u| ≤ hj)
    (hε : 4 * hi + 2 * hj < dT)
    (hd : 0 < mindActivity (G.state t) i - mindActivity (G.state t) j + dT)
    (hlog : G.data.activity.ν⁻¹ * Real.log ((mindActivity (G.state t) i -
      mindActivity (G.state t) j + dT) / (dT - (4 * hi + 2 * hj))) < m * G.pause true)
    (hbar : max G.reads.awarenessBar G.reads.attentionBar ≤
      targetAvg G j t (m * G.pause true) - 2 * hj) :
    dwellCount G t i ≤ m := by
  have hr : 0 ≤ (m : ℝ) * G.pause true := by have := G.pause_pos true; positivity
  have hcross := actual_crossing G ht hr hT hhi hhj hε hd hlog
  have hlow := (window_envelope G j ht hr hhj).1
  have hα := le_max_left G.reads.awarenessBar G.reads.attentionBar
  have hι := le_max_right G.reads.awarenessBar G.reads.attentionBar
  have hxj : max (targetAvg G j t (m * G.pause true) - 2 * hj) 0 ≤
      mindActivity (G.state (t + m * G.pause true)) j := hlow
  have h1 := le_max_left (targetAvg G j t (m * G.pause true) - 2 * hj) 0
  exact dwell_le_of_loss G hm (incumbent_loses G hY hcross (by linarith) (by linarith))

end Run

section Probability

open ProbabilityTheory
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J]

/-- On the common event the constant-noise run's innovation is the loaded original sources. -/
theorem admitted_driver (E : AdmittedExperiment Ω N n T Λ J) {ω : Ω}
    (hω : E.data.toPhysicalNoiseData.Good ω) (t : ℝ≥0) (c : CoordinateIndex (Fin N) n T Λ) :
    (E.data.toPhysicalNoiseData.globalData ω).driver t c =
      loadedSum (E.constant.matrix c) E.ground.brownian t ω := by
  change (if hz : E.data.toPhysicalNoiseData.Good ω then
      (⟨fun t ↦ E.data.toPhysicalNoiseData.driver.path t ω, hz.1⟩ :
        C(ℝ≥0, MindState (Fin N) n T Λ)) else 0) t c = _
  rw [dite_eq_left_of_eq_true (eq_true hω)]
  rfl

/-- **The original-noise excursion probability.** From any origin `s ≥ 0`, for finitely many
activity innovations with amplitude norms at most `G_d`, the simultaneous excursions stay below
`h_d` through `H` with probability at least `1 − 2Σ_d exp[−h_d²/(2G_d²H)]`. -/
theorem window_excursion (E : AdmittedExperiment Ω N n T Λ J) (s H : ℝ≥0) (hH : 0 < H)
    {D : Type*} [Fintype D] (c : D → Fin N) (h G : D → ℝ) (hh : ∀ d, 0 < h d)
    (hG : ∀ d, Real.sqrt (loadNormSq (E.constant.matrix (.inr (.inl (c d))))) ≤ G d) :
    1 - ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) ≤
      E.ground.μ.real {ω | ∀ d, ∀ r ∈ Icc (0 : ℝ) H,
        |innov (E.data.toPhysicalNoiseData.globalData ω) (c d) s r| < h d} := by
  have hprob := E.ground.probability
  set B := E.ground.brownian
  let B' : J → ℝ≥0 → Ω → ℝ := fun j t ω ↦ B j (s + t) ω - B j s ω
  have hB' : ∀ j, IsBrownianReal (B' j) E.ground.μ := fun j ↦ (E.ground.isBrownian j).shift s
  have hind : iIndepFun (fun j ω ↦ fun t ↦ B' j t ω) E.ground.μ :=
    E.ground.joint_independent.comp (fun _ (x : ℝ≥0 → ℝ) t ↦ x (s + t) - x s)
      (fun _ ↦ by fun_prop)
  have hbad := loaded_excursion_union hB' hind (fun d ↦ E.constant.matrix (.inr (.inl (c d))))
    H hH h G hh hG
  have hsum : ∑ d ∈ Finset.univ.filter (fun d ↦ E.constant.matrix (.inr (.inl (c d))) ≠ 0),
      2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) ≤
      ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
  set good := {ω | ∀ d, ∀ r ∈ Icc (0 : ℝ) H,
    |innov (E.data.toPhysicalNoiseData.globalData ω) (c d) s r| < h d}
  set bad := {ω | ∃ d, ∃ t ≤ H, h d ≤ |loadedSum (E.constant.matrix (.inr (.inl (c d)))) B' t ω|}
  have hnull : E.ground.μ {ω | ¬ E.data.toPhysicalNoiseData.Good ω} = 0 :=
    ae_iff.mp (physicalBrownian_good_ae E.data.toPhysicalNoiseData)
  have hcover : goodᶜ ⊆ bad ∪ {ω | ¬ E.data.toPhysicalNoiseData.Good ω} := by
    intro ω hω
    by_cases hg : E.data.toPhysicalNoiseData.Good ω
    · left
      simp only [good, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hω
      obtain ⟨d, r, hr, hle⟩ := hω
      refine ⟨d, r.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hr.2, ?_⟩
      have heq : innov (E.data.toPhysicalNoiseData.globalData ω) (c d) s r =
          loadedSum (E.constant.matrix (.inr (.inl (c d)))) B' r.toNNReal ω := by
        unfold innov
        rw [admitted_driver E hg, admitted_driver E hg]
        unfold loadedSum
        rw [← Finset.sum_sub_distrib]
        congr 1; funext j
        have : ((s : ℝ) + r).toNNReal = s + r.toNNReal := by
          rw [Real.toNNReal_add s.coe_nonneg hr.1, Real.toNNReal_coe]
        simp only [B', this, Real.toNNReal_coe]
        ring
      rwa [heq] at hle
    · right; exact hg
  have hmeas : E.ground.μ.real goodᶜ ≤ ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) := by
    calc E.ground.μ.real goodᶜ
        ≤ E.ground.μ.real (bad ∪ {ω | ¬ E.data.toPhysicalNoiseData.Good ω}) :=
          measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ E.ground.μ.real bad + E.ground.μ.real {ω | ¬ E.data.toPhysicalNoiseData.Good ω} :=
          measureReal_union_le _ _
      _ ≤ _ := by
          have hn' : E.ground.μ.real {ω | ¬ E.data.toPhysicalNoiseData.Good ω} = 0 := by
            rw [measureReal_def, hnull, ENNReal.toReal_zero]
          rw [hn', add_zero]
          exact hbad.trans hsum
  have hsplit : 1 ≤ E.ground.μ.real good + E.ground.μ.real goodᶜ := by
    rw [← probReal_univ (μ := E.ground.μ), ← union_compl_self good]
    exact measureReal_union_le _ _
  linarith

end Probability

end
end MindFormal.A1029AttentionTiming
