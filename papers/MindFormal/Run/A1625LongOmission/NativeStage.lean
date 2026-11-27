/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1625LongOmission.Activity
import MindFormal.Run.A1625LongOmission.StagePrice
import MindFormal.Run.A1043LongRunAttention.CoverBlock
import MindFormal.Tools.A699Shared.CutBrownian

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1625LongOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter A1043LongRunAttention A1029AttentionTiming A699Shared
open A1046GeneralNoiseAttention (act act_nonneg)
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
  (E : NoiseExperiment Ω N n T Λ J 𝒩)

def stageLength (H₀ : ℝ≥0) : ℝ≥0 :=
  ⟨ramp E.mind.drift.activity.ν + H₀ + E.mind.pause true, by
    have := ramp_pos E.mind.drift.activity.ν_pos
    have := E.admission.pause_positive true
    positivity⟩

theorem stageLength_pos (H₀ : ℝ≥0) : 0 < stageLength E H₀ := by
  change (0 : ℝ) < ramp E.mind.drift.activity.ν + H₀ + E.mind.pause true
  have := ramp_pos E.mind.drift.activity.ν_pos
  have := E.admission.pause_positive true
  positivity

def stageAmplitude (G : Fin N → ℝ) (Fb h : ℝ) : ℝ :=
  max (Real.sqrt (2 * momentStar E G)) (max (2 * (1 - E.mind.drift.activity.g))
    (4 / 3 * (4 * h + max E.mind.reads.awarenessBar
      (max (E.mind.reads.attentionBar + Fb) (4 * h + 2 * Fb)))))

def stagePrice (G : Fin N → ℝ) (H₀ : ℝ≥0) (h b : ℝ) : ℝ :=
  (8 / (3 * Real.pi)) ^ N * Real.exp (-(stageLength E H₀ : ℝ) *
    ∑ i, (Real.pi^2 * (G i)^2 / (8 * h^2) + (E.mind.drift.activity.ν)^2 * b^2 / (2 * (G i)^2)))

private def slope (j : Fin N) (b : ℝ) (k : Fin N) : ℝ :=
  stageSign j k * (E.mind.drift.activity.ν * b)

private theorem slope_sq (j k : Fin N) (b : ℝ) :
    (slope E j b k)^2 = E.mind.drift.activity.ν^2 * b^2 := by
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
  Icc ((s : ℝ) + ramp E.mind.drift.activity.ν) ((s : ℝ) + stageLength E H₀)

/-- Qualification, strict score separation, and actual IV events on the
closed hold. The qualified winner is selected during the first pause length. -/
def NativeHold (j : Fin N) (s H₀ : ℝ≥0) (ω : Ω) : Prop :=
  let P := E.data.toPhysicalNoiseData.globalData ω
  (∀ t ∈ holdInterval E s H₀,
    P.reads.awarenessBar < mindActivity (P.state t) j ∧
    P.reads.attentionBar < focusScore P t j ∧
    ∀ k : Fin N, k ≠ j → focusScore P t k < focusScore P t j) ∧
  (∀ k t l, P.event true k = some (t, l) → t ∈ holdInterval E s H₀ → l = j) ∧
  (∃ k t, P.event true k = some (t, j) ∧
    t ∈ Icc ((s : ℝ) + ramp E.mind.drift.activity.ν)
      ((s : ℝ) + ramp E.mind.drift.activity.ν + E.mind.pause true))

theorem hold_length (s H₀ : ℝ≥0) :
    (H₀ : ℝ) < ((s : ℝ) + stageLength E H₀) - ((s : ℝ) + ramp E.mind.drift.activity.ν) := by
  have hp := E.admission.pause_positive true
  change (H₀ : ℝ) < (s : ℝ) + (ramp E.mind.drift.activity.ν + H₀ + E.mind.pause true) -
    ((s : ℝ) + ramp E.mind.drift.activity.ν)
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
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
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
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H₀ : ℝ≥0) {h : ℝ} (hh : 0 < h) (b : ℝ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hAX : ∀ ω ∈ A, actMoment E (τ ω) ω ≤ 2 * momentStar E G) :
    ENNReal.ofReal (stagePrice E G H₀ h b) * E.ground.μ A ≤
      E.ground.μ (A ∩ stageSuccess E G j τ H₀ h b) := by
  have hA' : MeasurableSet[cutFiltration hτ 0] A := by rw [cutFiltration_zero]; exact hA
  rw [price_eq_grid E G j]
  refine (future_grid_price (cut_brownian_ground C.brownian hτ) 0 (stageLength_pos E H₀)
    G (slope E j b) hh C.positive hA').trans ?_
  exact measure_mono fun _ hw ↦ ⟨hw.1, hAX _ hw.1, hw.2⟩

private theorem reflected_hold (P : PhysicalGlobalData N n T Λ)
    (F : (Fin n → T → ℝ) → ℝ) {Fb h b M : ℝ}
    (hY : ∀ z, P.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hh : 0 < h) (hM : 0 ≤ M) (hbM : M < b) (hbT : 2 * (1 - P.data.activity.g) < b)
    (hbMargin : 4 / 3 * (4 * h + max P.reads.awarenessBar
      (max (P.reads.attentionBar + Fb) (4 * h + 2 * Fb))) < b)
    (j : Fin N) (s : ℝ≥0) (H₀ : ℝ≥0)
    (hx : ∀ i, mindActivity (P.state s) i ≤ M)
    (hξ : ∀ i, ∀ r ∈ Icc (s : ℝ) ((s : ℝ) + ramp P.data.activity.ν + H₀ + P.pause true),
      |P.driver r.toNNReal (.inr (.inl i)) - P.driver s (.inr (.inl i)) -
        stageSign j i * (P.data.activity.ν * b) * (r - s)| ≤ h) :
    ∀ t ∈ Icc ((s : ℝ) + ramp P.data.activity.ν)
      ((s : ℝ) + ramp P.data.activity.ν + H₀ + P.pause true),
      P.reads.awarenessBar < mindActivity (P.state t) j ∧
      P.reads.attentionBar < focusScore P t j ∧
      ∀ k : Fin N, k ≠ j → focusScore P t k < focusScore P t j := by
  set ν := P.data.activity.ν
  set Tp := 1 - P.data.activity.g
  set ℓ := ramp ν
  set L := ℓ + (H₀ : ℝ) + P.pause true
  have hν : 0 < ν := P.data.activity.ν_pos
  have hℓ : 0 < ℓ := ramp_pos hν
  have hTp : 0 < Tp := (P.target_bounds j 0).1.trans_lt (P.target_bounds j 0).2
  have hb0 : 0 ≤ b := hM.trans hbM.le
  intro t ht
  let u := t - s
  have hu : u ∈ Icc 0 L := ⟨by dsimp [u]; linarith [ht.1], by dsimp [u, L]; linarith [ht.2]⟩
  have hstage := stage_bounds P (a := (s : ℝ)) (D := L) (b := b) (δ := h) (M := M)
    s.coe_nonneg hb0 hh.le j hx (by
    intro i r hr
    rw [Real.toNNReal_coe]
    refine hξ i r ⟨hr.1, ?_⟩
    have hright : r ≤ (s : ℝ) + (ramp P.data.activity.ν + H₀ + P.pause true) := hr.2
    simpa only [add_assoc] using hright) hu
  have hut : (s : ℝ) + u = t := by dsimp [u]; ring
  rw [hut] at hstage
  have he : Real.exp (-ν * u) ≤ 1 / 4 := by
    rw [← exp_ramp hν]
    have hru : ramp ν ≤ u := by
      change ramp P.data.activity.ν ≤ t - (s : ℝ)
      linarith [ht.1]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hru (neg_nonpos.mpr hν.le))
  have hxj : 3 / 4 * b - 4 * h ≤ mindActivity (P.state t) j := by
    have hh' := mul_le_mul_of_nonneg_left he hb0
    linarith [hstage.1]
  have hfree : Tp - b + (M - (Tp - b)) * Real.exp (-ν * u) ≤ 0 := by
    have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ M - (Tp - b) by linarith)
    linarith
  have hxl (k : Fin N) (hk : k ≠ j) : mindActivity (P.state t) k ≤ 4 * h := by
    have h := hstage.2.1 k hk
    rw [max_eq_right hfree] at h
    linarith
  set m := max P.reads.awarenessBar (max (P.reads.attentionBar + Fb) (4 * h + 2 * Fb))
  have hm : m < 3 / 4 * b - 4 * h := by linarith
  have hα : P.reads.awarenessBar ≤ m := le_max_left _ _
  have hι : P.reads.attentionBar + Fb ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hgap : 4 * h + 2 * Fb ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hj := (abs_le.mp (hF (mindValue (P.state t) j))).1
  refine ⟨(hα.trans_lt hm).trans_le hxj, ?_, ?_⟩
  · rw [score_eq P F hY]
    linarith
  · intro k hk
    simp only [score_eq P F hY]
    have hupper := (abs_le.mp (hF (mindValue (P.state t) k))).2
    linarith [hxl k hk]

/-- The closed corridor supplies the strict B10.12 hold on the actual
native execution from its carried state and clock phase. -/
theorem stageSuccess_hold {G : Fin N → ℝ} (C : ActivityNoise E G)
    (F : (Fin n → T → ℝ) → ℝ) {Fb h b : ℝ}
    (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hh : 0 < h) (hb : stageAmplitude E G Fb h < b) (j : Fin N) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H₀ : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ω ∈ stageSuccess E G j τ H₀ h b → NativeHold E j (τ ω) H₀ ω := by
  filter_upwards [physical_driver_ae C, cutBrownian_original C.brownian τ,
    future_grid_allTime (cut_brownian_ground C.brownian hτ) 0 (stageLength E H₀)
      G (slope E j b) h] with ω hrow hcut hgrid hω
  let s := τ ω
  let P := E.data.toPhysicalNoiseData.globalData ω
  let M := Real.sqrt (2 * momentStar E G)
  have hν : P.data.activity.ν = E.mind.drift.activity.ν := rfl
  have hpa : P.pause true = E.mind.pause true := rfl
  have hx (i : Fin N) : mindActivity (P.state s) i ≤ M := by
    have h1 : (act E i s ω)^2 ≤ actMoment E s ω :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (act E k s ω)) (Finset.mem_univ i)
    have h2 := hω.1
    change actMoment E s ω ≤ 2 * momentStar E G at h2
    change act E i s ω ≤ M
    exact Real.le_sqrt_of_sq_le (h1.trans h2)
  obtain ⟨hbM, hbT, hbGap⟩ :
      M < b ∧ 2 * (1 - P.data.activity.g) < b ∧
        4 / 3 * (4 * h + max P.reads.awarenessBar
          (max (P.reads.attentionBar + Fb) (4 * h + 2 * Fb))) < b := by
    have hg : P.data.activity.g = E.mind.drift.activity.g := rfl
    have hreads : P.reads = E.mind.reads := rfl
    rw [hg, hreads]
    simpa only [M, stageAmplitude, max_lt_iff] using hb
  have hmarg := reflected_hold P F hY hF hh (Real.sqrt_nonneg _) hbM hbT hbGap j s H₀ hx (by
    intro i r hr
    have hr0 : 0 ≤ r := s.coe_nonneg.trans hr.1
    have hu : 0 ≤ r - s := sub_nonneg.mpr hr.1
    let u : ℝ≥0 := ⟨r - s, hu⟩
    have huL : u ≤ stageLength E H₀ := by
      change r - (s : ℝ) ≤ ramp E.mind.drift.activity.ν + H₀ + E.mind.pause true
      rw [hν, hpa] at hr
      linarith [hr.2]
    have hs : s + u = r.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal _ hr0]
      change (s : ℝ) + (r - s) = r
      ring
    have ht := hgrid hω.2 i u huL
    simp only [BrownianFiltration.future, zero_add, hcut, add_zero, sub_self, sub_zero,
      ← show s = τ ω from rfl, hs, slope] at ht
    rw [hrow i _, hrow i _, hν]
    convert ht using 2
    change _ = G i * (_ - _) - stageSign j i * (E.mind.drift.activity.ν * b) * (r - (s : ℝ))
    ring)
  have hstrict : ∀ t ∈ holdInterval E s H₀,
      P.reads.awarenessBar < mindActivity (P.state t) j ∧
      P.reads.attentionBar < focusScore P t j ∧
      ∀ k : Fin N, k ≠ j → focusScore P t k < focusScore P t j := by
    intro t ht
    apply hmarg
    rw [hν, hpa]
    refine ⟨ht.1, ?_⟩
    have hright : t ≤ (s : ℝ) + (ramp E.mind.drift.activity.ν + H₀ + E.mind.pause true) := ht.2
    simpa only [add_assoc] using hright
  have hw : ∀ t ∈ holdInterval E s H₀, NativeWinner (focusGuard P t) (focusScore P t) j := by
    intro t ht
    obtain ⟨ha, hι, hg⟩ := hstrict t ht
    apply dominant_wins P F hY t j ha.le
    · rw [← score_eq P F hY]; exact hι.le
    · intro k hk
      rw [← score_eq P F hY, ← score_eq P F hY]
      exact hg k hk
  refine ⟨hstrict, fun k t l he ht ↦ events_select P hw he ht, ?_⟩
  refine plateau_select P (a := (s : ℝ) + ramp E.mind.drift.activity.ν)
    (by have := ramp_pos E.mind.drift.activity.ν_pos; positivity) ?_
  intro t ht
  apply hw t
  constructor
  · exact ht.1
  · have ht' := ht.2
    change t ≤ ((s : ℝ) + ramp E.mind.drift.activity.ν) + P.pause true at ht'
    rw [hpa] at ht'
    change t ≤ (s : ℝ) + (ramp E.mind.drift.activity.ν + H₀ + E.mind.pause true)
    linarith [H₀.coe_nonneg]

end
end MindFormal.A1625LongOmission
