/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1648OwnNoiseOmission.Scalar
import MindFormal.Run.A1648OwnNoiseOmission.NativeClock
import MindFormal.Run.A1625LongOmission.StagePrice
import MindFormal.Run.A1043LongRunAttention.CoverBlock
import MindFormal.Tools.A699Shared.CutBrownian

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1648OwnNoiseOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter A1043LongRunAttention A1029AttentionTiming A699Shared
open A1625LongOmission (tubeGrid gridPrice future_grid_measurable future_grid_price future_grid_allTime)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB)

def stageLength (H₀ : ℝ≥0) : ℝ≥0 :=
  ⟨ramp (member E).drift.activity.ν + H₀ + (member E).pause true, by
    have := ramp_pos (member E).drift.activity.ν_pos
    have := E.observed.pause_positive () true
    positivity⟩

theorem stageLength_pos (H₀ : ℝ≥0) : 0 < stageLength E H₀ := by
  change (0 : ℝ) < ramp (member E).drift.activity.ν + H₀ + (member E).pause true
  have := ramp_pos (member E).drift.activity.ν_pos
  have := E.observed.pause_positive () true
  positivity

def stageAmplitude (G : Fin N → ℝ) (Fb h : ℝ) : ℝ :=
  max (Real.sqrt (2 * momentStar E G)) (max (2 * (1 - (member E).drift.activity.g))
    (4 / 3 * (4 * h + max (member E).reads.awarenessBar
      (max ((member E).reads.attentionBar + Fb) (4 * h + 2 * Fb)))))

def stagePrice (G : Fin N → ℝ) (H₀ : ℝ≥0) (h b : ℝ) : ℝ :=
  (8 / (3 * Real.pi)) ^ N * Real.exp (-(stageLength E H₀ : ℝ) *
    ∑ i, (Real.pi^2 * (G i)^2 / (8 * h^2) + ((member E).drift.activity.ν)^2 * b^2 / (2 * (G i)^2)))

private def slope (j : Fin N) (b : ℝ) (k : Fin N) : ℝ :=
  stageSign j k * ((member E).drift.activity.ν * b)

private theorem slope_sq (j k : Fin N) (b : ℝ) :
    (slope E j b k)^2 = (member E).drift.activity.ν^2 * b^2 := by
  by_cases h : k = j <;> simp [slope, stageSign, h, mul_pow]

private theorem price_eq_grid (G : Fin N → ℝ) (j : Fin N) (H₀ : ℝ≥0) (h b : ℝ) :
    stagePrice E G H₀ h b = gridPrice (stageLength E H₀) G (slope E j b) h := by
  simp [stagePrice, gridPrice, slope_sq]

theorem stagePrice_pos (G : Fin N → ℝ) (H₀ : ℝ≥0) (h b : ℝ) :
    0 < stagePrice E G H₀ h b := by
  unfold stagePrice
  positivity

/-- The end of the hold includes the original attention pause. -/
def holdInterval (s : ℝ≥0) (H₀ : ℝ≥0) : Set ℝ :=
  Icc ((s : ℝ) + ramp (member E).drift.activity.ν) ((s : ℝ) + stageLength E H₀)

/-- On the closed hold the favored content qualifies and wins every
recorded focus. A focus lands within the first pause length when the
inherited release has arrived by that deadline. -/
def NativeHold (j : Fin N) (s H₀ : ℝ≥0) (ω : Ω) : Prop :=
  (∀ t ∈ holdInterval E s H₀,
    (member E).reads.awarenessBar < act E j t.toNNReal ω ∧
    (member E).reads.attentionBar < focusScore E ω t j ∧
    ∀ k : Fin N, k ≠ j → focusScore E ω t k < focusScore E ω t j) ∧
  (∀ k t l, event E ω true k = some (t, l) → t ∈ holdInterval E s H₀ → l = j) ∧
  ((A699Shared.cutRelease E.observed
      (fun _ ↦ ((s : ℝ) + ramp (member E).drift.activity.ν).toNNReal) () ω true : ℝ) ≤
      (member E).pause true →
    ∃ k t, event E ω true k = some (t, j) ∧
      t ∈ Icc ((s : ℝ) + ramp (member E).drift.activity.ν)
        ((s : ℝ) + ramp (member E).drift.activity.ν + (member E).pause true))

theorem hold_length (s H₀ : ℝ≥0) :
    (H₀ : ℝ) < ((s : ℝ) + stageLength E H₀) - ((s : ℝ) + ramp (member E).drift.activity.ν) := by
  have hp := E.observed.pause_positive () true
  change (H₀ : ℝ) < (s : ℝ) + (ramp (member E).drift.activity.ν + H₀ + (member E).pause true) -
    ((s : ℝ) + ramp (member E).drift.activity.ν)
  linarith

/-- The success event is measured at the end of the stage, on the same run
on which the starting activity is tested. -/
def stageSuccess (G : Fin N → ℝ) (j : Fin N) (τ : Ω → ℝ≥0) (H₀ : ℝ≥0) (h b : ℝ) : Set Ω :=
  {ω | actMoment E (τ ω) ω ≤ 2 * momentStar E G} ∩
    (BrownianFiltration.future (cutBrownian (activityDriver E G) τ) 0 ⁻¹'
      tubeGrid (stageLength E H₀) G (slope E j b) h)

variable {E}

theorem stageSuccess_measurable {G : Fin N → ℝ} (C : ActivityNoise E G)
    (j : Fin N) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H₀ : ℝ≥0) (h b : ℝ) :
    MeasurableSet[cutFiltration hτ (stageLength E H₀)] (stageSuccess E G j τ H₀ h b) := by
  have hc := cut_brownian_ground C.brownian hτ
  have hm := future_grid_measurable hc 0 (stageLength E H₀) G (slope E j b) h
  rw [zero_add] at hm
  apply MeasurableSet.inter _ hm
  apply (cutFiltration hτ).mono (show (0 : ℝ≥0) ≤ stageLength E H₀ from bot_le)
  rw [cutFiltration_zero]
  exact measurableSet_le (actMoment_at_measurable E hτ) measurable_const

theorem stageSuccess_price {G : Fin N → ℝ} (C : ActivityNoise E G)
    (j : Fin N) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H₀ : ℝ≥0) {h : ℝ} (hh : 0 < h) (b : ℝ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hAX : ∀ ω ∈ A, actMoment E (τ ω) ω ≤ 2 * momentStar E G) :
    ENNReal.ofReal (stagePrice E G H₀ h b) * μ A ≤
      μ (A ∩ stageSuccess E G j τ H₀ h b) := by
  have hA' : MeasurableSet[cutFiltration hτ 0] A := by rw [cutFiltration_zero]; exact hA
  rw [price_eq_grid E G j]
  refine (future_grid_price (cut_brownian_ground C.brownian hτ) 0 (stageLength_pos E H₀)
    G (slope E j b) hh C.positive hA').trans ?_
  exact measure_mono fun _ hw ↦ ⟨hw.1, hAX _ hw.1, hw.2⟩

/-- The closed corridor supplies the B10.12 hold at the actual cut,
with the original finite state and both carried clock records. -/
theorem stageSuccess_hold {G : Fin N → ℝ} (C : ActivityNoise E G) (floor : A674GeneralNoise.FloorOnly E)
    (F : (Fin n → T → ℝ) → ℝ) {Fb h b : ℝ}
    (hY : ∀ z, (member E).reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hh : 0 < h) (hb : stageAmplitude E G Fb h < b) (j : Fin N) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H₀ : ℝ≥0) :
    ∀ᵐ ω ∂μ, ω ∈ stageSuccess E G j τ H₀ h b → NativeHold E j (τ ω) H₀ ω := by
  filter_upwards [slope_window C, scalar_dynamics C floor, E.observed.physical,
    cutBrownian_original C.brownian τ,
    future_grid_allTime (cut_brownian_ground C.brownian hτ) 0 (stageLength E H₀)
      G (slope E j b) h] with ω hw hd hphys hcut hgrid hω
  let s := τ ω
  let ν := (member E).drift.activity.ν
  let Tp := 1 - (member E).drift.activity.g
  let ℓ := ramp ν
  let ρ := (member E).pause true
  let M := Real.sqrt (2 * momentStar E G)
  have hν : 0 < ν := (member E).drift.activity.ν_pos
  have hℓ : 0 < ℓ := ramp_pos hν
  have hρ : 0 < ρ := E.observed.pause_positive () true
  have hTp : 0 < Tp := (actTarget_bounds E j s ω).1.trans_lt (actTarget_bounds E j s ω).2
  have hx (i : Fin N) : act E i s ω ≤ M := by
    apply Real.le_sqrt_of_sq_le
    exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg (act E k s ω)) (Finset.mem_univ i)).trans hω.1
  obtain ⟨hbM, hbT, hbGap⟩ :
      M < b ∧ 2 * Tp < b ∧ 4 / 3 * (4 * h + max (member E).reads.awarenessBar
        (max ((member E).reads.attentionBar + Fb) (4 * h + 2 * Fb))) < b := by
    simpa only [M, Tp, stageAmplitude, max_lt_iff] using hb
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := hM0.trans hbM.le
  have hξ (i : Fin N) (r : ℝ) (hr : r ∈ Icc (s : ℝ) ((s : ℝ) + stageLength E H₀)) :
      |G i * (activityDriver E G i r.toNNReal ω - activityDriver E G i s ω) -
        slope E j b i * (r - s)| ≤ h := by
    let u : ℝ≥0 := ⟨r - s, sub_nonneg.mpr hr.1⟩
    have huL : u ≤ stageLength E H₀ := by
      change r - (s : ℝ) ≤ (stageLength E H₀ : ℝ)
      linarith [hr.2]
    have hsu : s + u = r.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal _ (s.coe_nonneg.trans hr.1)]
      change (s : ℝ) + (r - s) = r
      ring
    have ht := hgrid hω.2 i u huL
    simpa only [BrownianFiltration.future, zero_add, hcut, add_zero, sub_self, sub_zero,
      ← show s = τ ω from rfl, hsu, show (u : ℝ) = r - s from rfl] using ht
  have hstrict : ∀ t ∈ holdInterval E s H₀,
      (member E).reads.awarenessBar < act E j t.toNNReal ω ∧
      (member E).reads.attentionBar < focusScore E ω t j ∧
      ∀ k : Fin N, k ≠ j → focusScore E ω t k < focusScore E ω t j := by
    intro t ht
    have hst : (s : ℝ) ≤ t := by linarith [ht.1]
    have htn : 0 ≤ t := s.coe_nonneg.trans hst
    let u := t - (s : ℝ)
    have he : Real.exp (-ν * u) ≤ 1 / 4 := by
      rw [← exp_ramp hν]
      have hlu : ramp ν ≤ u := by linarith [ht.1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlu (neg_nonpos.mpr hν.le))
    have htcut : s ≤ t.toNNReal := (Real.le_toNNReal_iff_coe_le htn).mpr hst
    have hcomp (i : Fin N) := hw hd i s t.toNNReal (slope E j b i) h htcut hh.le (by
      intro r hr
      exact hξ i r ⟨hr.1, (by simpa only [Real.coe_toNNReal _ htn] using hr.2 :
        r ≤ t).trans ht.2⟩)
    have slope_div (k : Fin N) : slope E j b k / ν = stageSign j k * b := by
      change stageSign j k * (ν * b) / ν = stageSign j k * b
      field_simp [hν.ne']
    have hxj : 3 / 4 * b - 4 * h ≤ act E j t.toNNReal ω := by
      have hsl : 0 ≤ slope E j b j := by
        simpa [slope, stageSign, ν] using mul_nonneg hν.le hb0
      have hl := (hcomp j).1 hsl
      have hdiv : slope E j b j / ν = b := by
        simp [slope_div, stageSign]
      change referenceActivity ν (slope E j b j / ν) (act E j s ω)
        ((t.toNNReal : ℝ) - s) - 2 * h ≤ _ at hl
      rw [hdiv, Real.coe_toNNReal _ htn] at hl
      unfold referenceActivity at hl
      have hact := (hphys () s).1 j
      change 0 ≤ act E j s ω at hact
      nlinarith [mul_nonneg hact (Real.exp_pos (-ν * u)).le, mul_le_mul_of_nonneg_left he hb0]
    have hxl (k : Fin N) (hk : k ≠ j) : act E k t.toNNReal ω ≤ 4 * h := by
      have hu := (hcomp k).2
      have hdiv : slope E j b k / ν = -b := by
        simp [slope_div, stageSign, hk]
      change _ ≤ max (referenceActivity ν (Tp + slope E j b k / ν)
        (act E k s ω) ((t.toNNReal : ℝ) - s)) 0 + 2 * h at hu
      rw [hdiv, Real.coe_toNNReal _ htn, ← sub_eq_add_neg] at hu
      have hfree : referenceActivity ν (Tp - b) (act E k s ω) u ≤ 0 := by
        have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ M - (Tp - b) by linarith)
        have hmon := mul_le_mul_of_nonneg_right (sub_le_sub_right (hx k) (Tp - b))
          (Real.exp_pos (-ν * u)).le
        unfold referenceActivity
        linarith
      rw [max_eq_right hfree] at hu
      linarith
    let m := max (member E).reads.awarenessBar
      (max ((member E).reads.attentionBar + Fb) (4 * h + 2 * Fb))
    have hm : m < 3 / 4 * b - 4 * h := by linarith
    have hα : (member E).reads.awarenessBar ≤ m := le_max_left _ _
    have hι : (member E).reads.attentionBar + Fb ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have hgap : 4 * h + 2 * Fb ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have hj := (abs_le.mp (hF (mindValue (E.observed.path () t.toNNReal ω) j))).1
    refine ⟨(hα.trans_lt hm).trans_le hxj, ?_, ?_⟩
    · rw [score_eq E ω t j (hphys () _) F hY]
      linarith
    · intro k hk
      simp only [score_eq E ω t _ (hphys () _) F hY]
      have hupper := (abs_le.mp (hF (mindValue (E.observed.path () t.toNNReal ω) k))).2
      linarith [hxl k hk]
  have hwin (t : ℝ) (ht : t ∈ holdInterval E s H₀) :
      NativeWinner (focusGuard E ω t) (focusScore E ω t) j :=
    dominant_wins E ω t j (hphys () _) (hstrict t ht).1.le
      (hstrict t ht).2.1.le (hstrict t ht).2.2
  refine ⟨hstrict, fun k t l he ht ↦ events_select E ω hwin he ht, fun hr ↦ ?_⟩
  have ha : 0 ≤ (s : ℝ) + ℓ := by positivity
  have hr' := (cut_release_le_pause_iff E (fun _ ↦ ((s : ℝ) + ℓ).toNNReal) ω true).mp hr
  rw [Real.coe_toNNReal _ ha] at hr'
  refine plateau_select E ω (a := (s : ℝ) + ℓ) ha hr' (fun t ht ↦ hwin t ⟨ht.1, ?_⟩)
  change t ≤ (s : ℝ) + (ℓ + (H₀ : ℝ) + ρ)
  linarith [ht.2, H₀.coe_nonneg]

end
end MindFormal.A1648OwnNoiseOmission
