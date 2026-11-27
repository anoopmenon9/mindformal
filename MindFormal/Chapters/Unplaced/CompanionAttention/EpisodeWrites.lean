/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Run.CompanionAttention.EpisodeWrites

/-! The signed V5 endpoint bills for arbitrary measurable native examination episodes. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 04.29.5, ORDER L866. On the measurable examination times S of the
actual native pulse, the complete binding enclosure bounds both terms
of II using the changing activities, traces, gain and full prediction.
The total endpoint mark is at least that positive write rate times
the actual episode duration, less the adverse full write off S and
one original relation-innovation budget over the entire horizon.
The ordinary floor-only geometry leaves links and values signed and
uncapped; all other writers, world input and both clocks stay live. -/
@[clause "04.29" 5]
theorem result_04_29_5_L866 (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (S : Set ℝ), MeasurableSet S →
      (∀ u ∈ Icc (0 : ℝ) H, u ∈ S → E.observed.rawMode u.toNNReal ω a i = 1) →
      ∀ aLo pLo pHi wHi error mLo outside b : ℝ, 0 ≤ outside →
      (∀ u ∈ Icc (0 : ℝ) H, u ∈ S →
        BindingEnclosure E a ω i j u.toNNReal u.toNNReal
          aLo pLo pHi wHi error mLo) →
      -outside ≤ (∫ u in (0 : ℝ)..H,
        Sᶜ.indicator (fun v ↦ writer E a ω v.toNNReal (.inl (i, j))) u) →
      |innovation E k a (.inl (i, j)) ω H - innovation E k a (.inl (i, j)) ω 0| ≤ b →
      mLo * bindingMargin (E.observed.member a).β aLo pLo pHi wHi error *
          (∫ u in (0 : ℝ)..H, S.indicator (fun _ ↦ (1 : ℝ)) u) - outside - b ≤
        mindRelation (E.observed.path a H ω) i j - mindRelation (E.observed.path a 0 ω) i j :=
  native_episode_binding E floor

/-- 04.29.6, ORDER L866. On the measurable times when the native pulse
examines the declared content and omits the receiver, the full omission
enclosure gives the signed loss of its predicted but unreturned relation.
The accumulated loss is at least its rate times that actual duration,
less all favorable full writes outside those times and the one original
relation-innovation allowance over the horizon. This uses both II terms,
the complete pool and changing III/D4 histories, with zero-only activity
reflection and both native races retained. -/
@[clause "04.29" 6]
theorem result_04_29_6_L866 (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (examined i j : Fin (N a)) (S : Set ℝ), MeasurableSet S →
      (∀ u ∈ Icc (0 : ℝ) H, u ∈ S →
        E.observed.rawMode u.toNNReal ω a examined = 1 ∧
        E.observed.rawMode u.toNNReal ω a i = 0) →
      ∀ pLo pHi prediction inactive mLo outside b : ℝ, 0 ≤ outside →
      (∀ u ∈ Icc (0 : ℝ) H, u ∈ S →
        OmissionEnclosure E a ω i j u.toNNReal u.toNNReal
          pLo pHi prediction inactive mLo) →
      (∫ u in (0 : ℝ)..H,
        Sᶜ.indicator (fun v ↦ writer E a ω v.toNNReal (.inl (i, j))) u) ≤ outside →
      |innovation E k a (.inl (i, j)) ω H - innovation E k a (.inl (i, j)) ω 0| ≤ b →
      mLo * omissionMargin (E.observed.member a).β pLo pHi prediction inactive *
          (∫ u in (0 : ℝ)..H, S.indicator (fun _ ↦ (1 : ℝ)) u) - outside - b ≤
        mindRelation (E.observed.path a 0 ω) i j - mindRelation (E.observed.path a H ω) i j :=
  native_episode_omission E floor

end
end MindFormal.CompanionAttention
