/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.WriteBounds
import MindFormal.Tools.CompanionAttention.EpisodeBudget

/-! V5 for measured actual examination time, including the complete signed
writer on the complement and one original total innovation increment. -/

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

theorem native_episode_binding (floor : A674GeneralNoise.FloorOnly E) :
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
        mindRelation (E.observed.path a H ω) i j - mindRelation (E.observed.path a 0 ω) i j := by
  filter_upwards [native_relation_interval E floor, E.observed.physical]
    with ω he hp k a H hH i j S hS _ aLo pLo pHi wHi error mLo outside b _ enc hout hn
  obtain ⟨hint, hinc⟩ := he k a H hH i j 0 H H.coe_nonneg le_rfl
  simp only [NNReal.coe_zero] at hinc hint
  have hb := episode_integral_lower
    (δ := mLo * bindingMargin (E.observed.member a).β aLo pLo pHi wHi error)
    H.coe_nonneg hS hint ?_ hout
  · linarith [(abs_le.mp hn).1]
  intro u hu hs
  have en := enc u hu hs
  have htime : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
  rcases en.bounds u (by simp only [htime, mem_Icc, le_refl, and_self]) with
    ⟨hpL, hpH, hx, hW, hE, hm⟩
  rw [native_relation_writer]
  exact signed_binding_bound (E.admitted a).binding_positive.le
    (E.admitted a).binding_lt_one.le en.activity_positive.le
    ((E.admitted a).presence_nonnegative _ ((hp a u.toNNReal).2 j))
    hpL hpH hx hW en.separated en.error_nonnegative hE
    en.gain_positive.le hm en.margin_positive

theorem native_episode_omission (floor : A674GeneralNoise.FloorOnly E) :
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
        mindRelation (E.observed.path a 0 ω) i j - mindRelation (E.observed.path a H ω) i j := by
  filter_upwards [native_relation_interval E floor, E.observed.physical]
    with ω he hp k a H hH examined i j S hS _ pLo pHi prediction inactive mLo outside b
      _ enc hout hn
  obtain ⟨hint, hinc⟩ := he k a H hH i j 0 H H.coe_nonneg le_rfl
  simp only [NNReal.coe_zero] at hinc hint
  have hout' : -outside ≤ ∫ u in (0 : ℝ)..H,
      Sᶜ.indicator (fun v ↦ -writer E a ω v.toNNReal (.inl (i, j))) u := by
    simp only [indicator_neg, intervalIntegral.integral_neg]
    linarith
  have hb := episode_integral_lower
    (δ := mLo * omissionMargin (E.observed.member a).β pLo pHi prediction inactive)
    H.coe_nonneg hS hint.neg ?_ hout'
  · simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hb
    linarith [(abs_le.mp hn).2]
  intro u hu hs
  simp only [Pi.neg_apply]
  have en := enc u hu hs
  have htime : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
  rcases en.bounds u (by simp only [htime, mem_Icc, le_refl, and_self]) with
    ⟨hpL, hpH, hd, hS, hW, hx, hm⟩
  have hsigned := signed_omission_bound (E.admitted a).binding_positive.le
    (E.admitted a).binding_lt_one.le
    ((E.admitted a).presence_nonnegative _ ((hp a u.toNNReal).2 j))
    hpL hpH hS en.prediction_positive.le ((hp a u.toNNReal).1 i) hx hW
    en.gain_positive.le hm en.margin_positive
  rw [native_relation_writer, hd, zero_sub]
  dsimp only [nativePresence]
  linarith

end
end MindFormal.CompanionAttention
