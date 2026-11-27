/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.CoverBounds
import MindFormal.Run.A1647OwnNoiseCover.OriginalRun
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover

noncomputable section

open Set MeasureTheory ProbabilityTheory A1043LongRunAttention
open scoped NNReal ENNReal

/-- Paper 2 draft 12, P2.5.6. The complete admitted physical I–V/D4 run
uses its own predictable rows on its original usual filtration, possibly
with countably many primitive sources. Its sole reflection is at zero
activity. The actual activity remainders are positive sizes times a finite
standard Brownian vector on that filtration. Relation and value writers
retain their full native state, input and pulse dependence and joint
covariation. The bounded value term preserves the attention read's
coordinatewise monotonicity from admission. From any finite stopping
origin, both releases and the live focus pulse belong to the same native
calendar. The elapsed equations retain every original row and the usual
conditions. In the small-moment region the next block covers with conditional
probability at least the printed price. The elapsed time through the actual
first visit of every label has the printed conditional mean and geometric
tail bounds and is almost surely finite. The stopped inequalities test
every event in the full information at the origin. Integrating the
corresponding nonnegative conditional mean or conditional probability
over those events gives the tests, and the tests recover the conditional
inequalities by comparison on measurable events. -/
theorem result_P2_5_6_L1647
    {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
    {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    [ℱ.IsRightContinuous] {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (E : Run hB N n T Λ) (hN : 2 ≤ N) (floor : FloorOnly E) (clocks : CarriedClocks E)
    (G : Fin N → ℝ) (W : Fin N → ℝ≥0 → Ω → ℝ) (D : ActivityNoise E G W)
    (F : (Fin n → T → ℝ) → ℝ) {Jb h b : ℝ}
    (hY : ∀ z, (mind E).reads.attention z = z.val.1 + F z.val.2)
    (hF : ∀ v, |F v| ≤ Jb) (hh : 0 < h)
    (hb : max (Real.sqrt (2 * momentStar E G))
      (max (2 * (1 - (mind E).activity.g))
        (4 / 3 * (4 * h + max (mind E).reads.awarenessBar
          (max ((mind E).reads.attentionBar + Jb) (4 * h + 2 * Jb))))) < b)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    let X₀ := fun ω ↦ actMoment E (τ ω) ω
    let Xs := momentStar E G
    let L := blockLen E
    let a := blockDecay E
    let d := (1 - a) * Xs
    let p := blockPrice E G h b
    let χ := p / (2 * d)
    let γ := p * (1 - a) / (2 * (1 - a + p))
    (∀ A : Set Ω, MeasurableSet[hτ.measurableSpace] A →
      (∀ ω ∈ A, X₀ ω ≤ 2 * Xs) →
      ENNReal.ofReal p * μ A ≤ μ (A ∩ coveredWithin E τ L)) ∧
    (∀ A : Set Ω, MeasurableSet[hτ.measurableSpace] A →
      let x := ∫⁻ ω in A, ENNReal.ofReal (X₀ ω) ∂μ
      (∫⁻ ω in A, coverTimeAt E τ ω ∂μ) ≤
          (L : ℝ≥0∞) * (x / ENNReal.ofReal d + ENNReal.ofReal (2 / p) * μ A) ∧
        ∀ m : ℕ, 1 ≤ m → μ (A ∩ {ω | ENNReal.ofReal (m * (L : ℝ)) < coverTimeAt E τ ω}) ≤
          ENNReal.ofReal ((1 - γ) ^ m) * (μ A + ENNReal.ofReal χ * x)) ∧
    (∀ᵐ ω ∂μ, coverTimeAt E τ ω < ⊤) ∧ NativeCut E hτ := by
  obtain ⟨hbX, hb'⟩ := max_lt_iff.mp hb
  obtain ⟨hbT, hbB⟩ := max_lt_iff.mp hb'
  have hN' : 0 < N := by omega
  refine ⟨fun _ hA hX ↦ native_block_chance E floor D clocks hN' F hY hF hh hbX hbT hbB hτ hA hX,
    ?_, native_cover_finite E floor D clocks hN' F hY hF hh hbX hbT hbB hτ,
    native_cut E hnull floor hτ⟩
  intro A hA
  obtain ⟨hm, ht⟩ := native_cover_bounds E floor D clocks hN' F hY hF hh hbX hbT hbB hτ hA
  exact ⟨hm, fun m _ ↦ ht m⟩

/-- The original native cut on a finite primitive source bank. -/
abbrev FiniteNativeCut
    {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
    {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : Run hB N n T Λ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) : Prop :=
  NativeCut E hτ

/-- Paper 2 draft 12, P2.5.6. The complete admitted physical I–V/D4 run
uses its own predictable rows on its original usual filtration, with
finitely many primitive sources. Its sole reflection is at zero
activity. The actual activity remainders are positive sizes times a finite
standard Brownian vector on that filtration. Relation and value writers
retain their full native state, input and pulse dependence and joint
covariation. The bounded value term preserves the attention read's
coordinatewise monotonicity from admission. From any finite stopping
origin, both releases and the live focus pulse belong to the same native
calendar. The elapsed equations retain every original row and the usual
conditions. In the small-moment region the next block covers with conditional
probability at least the printed price. The elapsed time through the actual
first visit of every label has the printed conditional mean and geometric
tail bounds and is almost surely finite. The stopped inequalities test
every event in the full information at the origin. Integrating the
corresponding nonnegative conditional mean or conditional probability
over those events gives the tests, and the tests recover the conditional
inequalities by comparison on measurable events. -/
@[clause "P2.5" 6]
theorem result_P2_5_6_L1651
    {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
    {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    [ℱ.IsRightContinuous] {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (E : Run hB N n T Λ) (hN : 2 ≤ N) (floor : FloorOnly E) (clocks : CarriedClocks E)
    (G : Fin N → ℝ) (W : Fin N → ℝ≥0 → Ω → ℝ) (D : ActivityNoise E G W)
    (F : (Fin n → T → ℝ) → ℝ) {Jb h b : ℝ}
    (hY : ∀ z, (mind E).reads.attention z = z.val.1 + F z.val.2)
    (hF : ∀ v, |F v| ≤ Jb) (hh : 0 < h)
    (hb : max (Real.sqrt (2 * momentStar E G))
      (max (2 * (1 - (mind E).activity.g))
        (4 / 3 * (4 * h + max (mind E).reads.awarenessBar
          (max ((mind E).reads.attentionBar + Jb) (4 * h + 2 * Jb))))) < b)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    let X₀ := fun ω ↦ actMoment E (τ ω) ω
    let Xs := momentStar E G
    let L := blockLen E
    let a := blockDecay E
    let d := (1 - a) * Xs
    let p := blockPrice E G h b
    let χ := p / (2 * d)
    let γ := p * (1 - a) / (2 * (1 - a + p))
    (∀ A : Set Ω, MeasurableSet[hτ.measurableSpace] A →
      (∀ ω ∈ A, X₀ ω ≤ 2 * Xs) →
      ENNReal.ofReal p * μ A ≤ μ (A ∩ coveredWithin E τ L)) ∧
    (∀ A : Set Ω, MeasurableSet[hτ.measurableSpace] A →
      let x := ∫⁻ ω in A, ENNReal.ofReal (X₀ ω) ∂μ
      (∫⁻ ω in A, coverTimeAt E τ ω ∂μ) ≤
          (L : ℝ≥0∞) * (x / ENNReal.ofReal d + ENNReal.ofReal (2 / p) * μ A) ∧
        ∀ m : ℕ, 1 ≤ m → μ (A ∩ {ω | ENNReal.ofReal (m * (L : ℝ)) < coverTimeAt E τ ω}) ≤
          ENNReal.ofReal ((1 - γ) ^ m) * (μ A + ENNReal.ofReal χ * x)) ∧
    (∀ᵐ ω ∂μ, coverTimeAt E τ ω < ⊤) ∧ FiniteNativeCut E hτ :=
  result_P2_5_6_L1647 hnull E hN floor clocks G W D F hY hF hh hb τ hτ

section FiniteGround

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {Q : EquationGround Ω J} {I : EquationInstance N n T Λ J}
  [Q.filtration.IsRightContinuous]

local instance : IsProbabilityMeasure Q.μ := Q.probability

/-- The same public cover bound specializes to the original G01 construction
with its literal start, native records and original finite source bank. -/
theorem finite_g01_cover
    (S : EquationStart Q N n T Λ) (A : InstanceAdmission I)
    (hQ : CompletedEquationGround Q) (U : ConstructedWorld I Q) (hN : 2 ≤ N)
    (G : Fin N → ℝ) (W : Fin N → ℝ≥0 → Ω → ℝ)
    (D : ActivityNoise (G01.complete S A hQ U) G W)
    (F : (Fin n → T → ℝ) → ℝ) {Jb h b : ℝ}
    (hY : ∀ z, I.reads.attention z = z.val.1 + F z.val.2)
    (hF : ∀ v, |F v| ≤ Jb) (hh : 0 < h)
    (hb : max (Real.sqrt (2 * momentStar (G01.complete S A hQ U) G))
      (max (2 * (1 - I.activity.g))
        (4 / 3 * (4 * h + max I.reads.awarenessBar
          (max (I.reads.attentionBar + Jb) (4 * h + 2 * Jb))))) < b)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime Q.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    let E := G01.complete S A hQ U
    let X₀ := fun ω ↦ actMoment E (τ ω) ω
    let Xs := momentStar E G
    let L := blockLen E
    let a := blockDecay E
    let d := (1 - a) * Xs
    let p := blockPrice E G h b
    let χ := p / (2 * d)
    let γ := p * (1 - a) / (2 * (1 - a + p))
    (∀ A : Set Ω, MeasurableSet[hτ.measurableSpace] A →
      (∀ ω ∈ A, X₀ ω ≤ 2 * Xs) →
      ENNReal.ofReal p * Q.μ A ≤ Q.μ (A ∩ coveredWithin E τ L)) ∧
    (∀ A : Set Ω, MeasurableSet[hτ.measurableSpace] A →
      let x := ∫⁻ ω in A, ENNReal.ofReal (X₀ ω) ∂Q.μ
      (∫⁻ ω in A, coverTimeAt E τ ω ∂Q.μ) ≤
          (L : ℝ≥0∞) * (x / ENNReal.ofReal d + ENNReal.ofReal (2 / p) * Q.μ A) ∧
        ∀ m : ℕ, 1 ≤ m → Q.μ (A ∩ {ω | ENNReal.ofReal (m * (L : ℝ)) < coverTimeAt E τ ω}) ≤
          ENNReal.ofReal ((1 - γ) ^ m) * (Q.μ A + ENNReal.ofReal χ * x)) ∧
    (∀ᵐ ω ∂Q.μ, coverTimeAt E τ ω < ⊤) ∧ NativeCut E hτ :=
  result_P2_5_6_L1647 hQ (G01.complete S A hQ U) hN
    (G01.complete_floor S A hQ U) (G01.complete_clocks S A hQ U) G W D F hY hF hh hb τ hτ

end FiniteGround

end
end MindFormal.A1647OwnNoiseCover
