/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1648OwnNoiseOmission.Recurrence
import MindFormal.Run.A759CompleteRestart.CutNative
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1648OwnNoiseOmission
noncomputable section
open Set MeasureTheory Filter A1043LongRunAttention A699Shared
open ProbabilityTheory A759CompleteRestart
open A1625LongOmission (blockStart)
open scoped NNReal ENNReal

/-- **P2.5.7, L1648.** The complete admitted I–V/D4 run supplies its finite
or countable original source equations on exhausting stopping windows, the
native activity floor at zero, and the causal receipts. The finite activity
vector has positive sizes and independent normalized actual activity
innovations on the original filtration. The attention read is activity plus
a bounded value term, with coordinatewise value monotonicity supplied by
admission.

For distinct contents and any finite stopping origin τ, let
`Xτ = Σᵢ xᵢ(τ)²` and `X* = Σᵢ ((1−g)² + Gᵢ²/ν)`. Take `h > 0` and
`b > max(√(2X*), 2(1−g), (4/3)(4h + max(α, ι+Fb, 4h+2Fb)))`, where
`Fb` bounds the value read. The single stage has length
`L = log(4)/ν + H₀ + ρ`. Each entering-history event with `Xτ ≤ 2X*` has
success probability at least
`p = (8/(3π))^N exp(−L Σᵢ (π²Gᵢ²/(8h²) + ν²b²/(2Gᵢ²)))`.

The favored content is aware and strictly above the attention threshold and
every other score on the closed hold. It wins every native focus there,
with a selection within the first pause when the actual residual at hold
start is at most one pause. The hold omits the excluded content for strictly
longer than the requested length, including when that length is zero.
The conditional mean through the first successful stage is at most
`L (Xτ / ((1−exp(−νL)) X*) + 2/p)`, finite at each entering state.
Almost surely the excluded content has arbitrarily long consecutive native
intervisit gaps. Each cut reads the same original state and records, including
the focus pulse, action receipts and both residual releases. Its native
increment equations use all the original rows stopped after the cut. -/
theorem result_P2_5_7_L1648
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Countable J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    (G : Fin N → ℝ) (C : ActivityNoise E G)
    (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
    (hY : ∀ z, (member E).reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (i j : Fin N) (hij : i ≠ j) (H₀ : ℝ≥0) {h b : ℝ}
    (hh : 0 < h) (hb : stageAmplitude E G Fb h < b) :
    (∀ (τ : Ω → ℝ≥0)
      (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))),
      MeasurableSet[cutFiltration hτ (stageLength E H₀)] (stageSuccess E G j τ H₀ h b) ∧
      (∀ A, MeasurableSet[hτ.measurableSpace] A →
        (∀ ω ∈ A, actMoment E (τ ω) ω ≤ 2 * momentStar E G) →
        ENNReal.ofReal (stagePrice E G H₀ h b) * μ A ≤
          μ (A ∩ stageSuccess E G j τ H₀ h b)) ∧
      (∀ᵐ ω ∂μ, ω ∈ stageSuccess E G j τ H₀ h b →
        NativeHold E j (τ ω) H₀ ω ∧
        (H₀ : ℝ) < ((τ ω : ℝ) + stageLength E H₀) - ((τ ω : ℝ) + ramp (member E).drift.activity.ν) ∧
        ∀ k t, event E ω true k = some (t, i) →
          t ∉ holdInterval E (τ ω) H₀) ∧
      Measurable (stageWait E G j τ H₀ h b) ∧
      (∀ ω, waitBound E G τ H₀ h b ω < ⊤) ∧
      (∀ᵐ ω ∂μ,
        condLExp hτ.measurableSpace μ (stageWait E G j τ H₀ h b) ω ≤ waitBound E G τ H₀ h b ω) ∧
      (∀ᵐ ω ∂μ, ∃ m,
        ω ∈ successes E G j τ H₀ h b m ∧
        (∀ k < m, ω ∉ successes E G j τ H₀ h b k) ∧
        NativeHold E j (blockStart (τ ω) (stageLength E H₀) m) H₀ ω ∧
        stageWait E G j τ H₀ h b ω = (stageLength E H₀ : ℝ≥0∞) * ((m : ℝ≥0∞) + 1)) ∧
      CutNative hB E.observed.member hτ (cutObserved E.observed hτ)
        (cutEmit E.observed E.receipts τ)) ∧
    ∀ᵐ ω ∂μ, ∀ D : ℝ, ∃ k₁ k₂ t₁ t₂,
      event E ω true k₁ = some (t₁, i) ∧
      event E ω true k₂ = some (t₂, i) ∧
      t₁ < t₂ ∧ D < t₂ - t₁ ∧
      ∀ k u, event E ω true k = some (u, i) →
        u ∉ Ioo t₁ t₂ := by
  refine ⟨fun τ hτ ↦ ?_, consecutive_gaps C floor hij F hY hF hh hb⟩
  obtain ⟨hm, hbound⟩ := conditional_wait C floor j hτ H₀ hh b
  refine ⟨stageSuccess_measurable C j hτ H₀ h b,
    fun _ hA hX ↦ stageSuccess_price C j hτ H₀ hh b hA hX, ?_, hm,
    waitBound_finite C (τ := τ) H₀ (h := h) b j, hbound.mono (fun _ hx ↦ hx.1), ?_,
    actual_cutNative hB E floor hτ⟩
  · filter_upwards [stageSuccess_hold C floor F hY hF hh hb j hτ H₀] with ω hhold hω
    have hnative := hhold hω
    exact ⟨hnative, hold_length E (τ ω) H₀, fun k t he ht ↦ hij (hnative.2.1 k t i he ht)⟩
  · filter_upwards [first_success_ae C floor j hτ H₀ hh b,
      ae_all_iff.mpr (fun m ↦ stageSuccess_hold C floor F hY hF hh hb j
        (block_stopping hτ (stageLength E H₀) m) H₀)] with ω hfirst hhold
    obtain ⟨m, hm, hprev, hwait⟩ := hfirst
    exact ⟨m, hm, hprev, hhold m hm, hwait⟩

-- The tag specifies `Fintype J` for the original source family. Its
-- countability is used by the existing proof of the native cut equations.
set_option linter.unusedFintypeInType false in
/-- **P2.5.7, L1652.** The complete admitted I–V/D4 run has finitely many
primitive Brownian sources. It supplies the original source equations on
exhausting stopping windows, the native activity floor at zero, and the
causal receipts. The finite activity vector has positive sizes and
independent normalized actual activity innovations on the original
filtration. The attention read is activity plus a bounded value term,
with coordinatewise value monotonicity supplied by admission.

For distinct contents and any finite stopping origin τ, let
`Xτ = Σᵢ xᵢ(τ)²` and `X* = Σᵢ ((1−g)² + Gᵢ²/ν)`. Take `h > 0` and
`b > max(√(2X*), 2(1−g), (4/3)(4h + max(α, ι+Fb, 4h+2Fb)))`, where
`Fb` bounds the value read. The single stage has length
`L = log(4)/ν + H₀ + ρ`. Each entering-history event with `Xτ ≤ 2X*` has
success probability at least
`p = (8/(3π))^N exp(−L Σᵢ (π²Gᵢ²/(8h²) + ν²b²/(2Gᵢ²)))`.

The favored content is aware and strictly above the attention threshold and
every other score on the closed hold. It wins every native focus there,
with a selection within the first pause when the actual residual at hold
start is at most one pause. The hold omits the excluded content for strictly
longer than the requested length, including when that length is zero.
The conditional mean through the first successful stage is at most
`L (Xτ / ((1−exp(−νL)) X*) + 2/p)`, finite at each entering state.
Almost surely the excluded content has arbitrarily long consecutive native
intervisit gaps. Each cut reads the same original state and records, including
the focus pulse, action receipts and both residual releases. Its native
increment equations use all the original rows stopped after the cut. -/
@[clause "P2.5" 7]
theorem result_P2_5_7_L1652
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    (G : Fin N → ℝ) (C : ActivityNoise E G)
    (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
    (hY : ∀ z, (member E).reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (i j : Fin N) (hij : i ≠ j) (H₀ : ℝ≥0) {h b : ℝ}
    (hh : 0 < h) (hb : stageAmplitude E G Fb h < b) :
    (∀ (τ : Ω → ℝ≥0)
      (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))),
      MeasurableSet[cutFiltration hτ (stageLength E H₀)] (stageSuccess E G j τ H₀ h b) ∧
      (∀ A, MeasurableSet[hτ.measurableSpace] A →
        (∀ ω ∈ A, actMoment E (τ ω) ω ≤ 2 * momentStar E G) →
        ENNReal.ofReal (stagePrice E G H₀ h b) * μ A ≤
          μ (A ∩ stageSuccess E G j τ H₀ h b)) ∧
      (∀ᵐ ω ∂μ, ω ∈ stageSuccess E G j τ H₀ h b →
        NativeHold E j (τ ω) H₀ ω ∧
        (H₀ : ℝ) < ((τ ω : ℝ) + stageLength E H₀) - ((τ ω : ℝ) + ramp (member E).drift.activity.ν) ∧
        ∀ k t, event E ω true k = some (t, i) →
          t ∉ holdInterval E (τ ω) H₀) ∧
      Measurable (stageWait E G j τ H₀ h b) ∧
      (∀ ω, waitBound E G τ H₀ h b ω < ⊤) ∧
      (∀ᵐ ω ∂μ,
        condLExp hτ.measurableSpace μ (stageWait E G j τ H₀ h b) ω ≤ waitBound E G τ H₀ h b ω) ∧
      (∀ᵐ ω ∂μ, ∃ m,
        ω ∈ successes E G j τ H₀ h b m ∧
        (∀ k < m, ω ∉ successes E G j τ H₀ h b k) ∧
        NativeHold E j (blockStart (τ ω) (stageLength E H₀) m) H₀ ω ∧
        stageWait E G j τ H₀ h b ω = (stageLength E H₀ : ℝ≥0∞) * ((m : ℝ≥0∞) + 1)) ∧
      CutNative hB E.observed.member hτ (cutObserved E.observed hτ)
        (cutEmit E.observed E.receipts τ)) ∧
    ∀ᵐ ω ∂μ, ∀ D : ℝ, ∃ k₁ k₂ t₁ t₂,
      event E ω true k₁ = some (t₁, i) ∧
      event E ω true k₂ = some (t₂, i) ∧
      t₁ < t₂ ∧ D < t₂ - t₁ ∧
      ∀ k u, event E ω true k = some (u, i) →
        u ∉ Ioo t₁ t₂ :=
  result_P2_5_7_L1648 E floor G C F hY hF i j hij H₀ hh hb

end
end MindFormal.A1648OwnNoiseOmission
