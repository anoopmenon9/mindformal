/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.WriteAndRace

/-! Exact signed rating change for arbitrary admitted response maps. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativeRating (a : A) (ω : Ω) (i : Fin (N a)) (τ : V a)
    (ℓ : Fin (n a) → ℝ) (t : ℝ≥0) : ℝ :=
  ∑ b, ℓ b * mindValue (E.observed.path a t ω) i b τ

def nativeRatingResponse (a : A) (ω : Ω) (τ : V a)
    (ℓ : Fin (n a) → ℝ) (t : ℝ≥0) : ℝ :=
  ∑ b, ℓ b * (E.observed.member a).η b * (E.observed.member a).response
    (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
      (E.observed.path a t ω) τ) b

theorem native_rating_identity (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (τ : V a) (ℓ : Fin (n a) → ℝ) (s t : ℝ≥0),
      s ≤ t → t ≤ H →
      (nativeRating E a ω i τ ℓ t - nativeRating E a ω j τ ℓ t) -
        (nativeRating E a ω i τ ℓ s - nativeRating E a ω j τ ℓ s) =
      (∫ u in (s : ℝ)..(t : ℝ),
        (nativePresence E a ω i u.toNNReal - nativePresence E a ω j u.toNNReal) *
          nativeRatingResponse E a ω τ ℓ u.toNNReal) +
      ∑ b, ℓ b *
        ((innovation E k a (.inr (.inr (.inl (i, b, τ)))) ω t -
            innovation E k a (.inr (.inr (.inl (i, b, τ)))) ω s) -
          (innovation E k a (.inr (.inr (.inl (j, b, τ)))) ω t -
            innovation E k a (.inr (.inr (.inl (j, b, τ)))) ω s)) := by
  filter_upwards [GivenHistoryDynamics.coordinate_increment E, coordinate_dynamics E,
    A674GeneralNoise.floor_only_push E floor]
    with ω he hd hp k a H hH i j τ ℓ s t hst ht
  let c (i : Fin (N a)) (b : Fin (n a)) :=
    (Sum.inr (Sum.inr (Sum.inl (i, b, τ))) : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
  have hi (i : Fin (N a)) (b : Fin (n a)) :
      IntervalIntegrable (fun u : ℝ ↦ writer E a ω u.toNNReal (c i b)) volume s t := by
    apply (hd k a H hH (c i b)).1.mono_set
    rw [uIcc_of_le (show (s : ℝ) ≤ t from hst), uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc s.coe_nonneg ht
  have hc (i : Fin (N a)) (b : Fin (n a)) :
      mindValue (E.observed.path a t ω) i b τ -
          mindValue (E.observed.path a s ω) i b τ =
        (∫ u in (s : ℝ)..(t : ℝ), writer E a ω u.toNNReal (c i b)) +
          (innovation E k a (c i b) ω t - innovation E k a (c i b) ω s) := by
    simpa only [c, mindValue, (hp a t).2.1 i b τ, (hp a s).2.1 i b τ,
      sub_self, add_zero] using he k a H hH (c i b) s t hst ht
  have hsum (u : ℝ) :
      (∑ b, ℓ b * (writer E a ω u.toNNReal (c i b) - writer E a ω u.toNNReal (c j b))) =
        (nativePresence E a ω i u.toNNReal - nativePresence E a ω j u.toNNReal) *
          nativeRatingResponse E a ω τ ℓ u.toNNReal := by
    rw [nativeRatingResponse, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [writer, assembledDrift, c, nativePresence, EquationInstance.drift]
    ring
  calc
    _ = ∑ b, ℓ b * ((mindValue (E.observed.path a t ω) i b τ -
        mindValue (E.observed.path a s ω) i b τ) -
        (mindValue (E.observed.path a t ω) j b τ -
        mindValue (E.observed.path a s ω) j b τ)) := by
      simp only [nativeRating, mul_sub, Finset.sum_sub_distrib]
      ring
    _ = (∑ b, ∫ u in (s : ℝ)..(t : ℝ),
          ℓ b * (writer E a ω u.toNNReal (c i b) - writer E a ω u.toNNReal (c j b))) +
        ∑ b, ℓ b * ((innovation E k a (c i b) ω t - innovation E k a (c i b) ω s) -
          (innovation E k a (c j b) ω t - innovation E k a (c j b) ω s)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [hc i b, hc j b, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hi i b) (hi j b)]
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_finsetSum
        (fun b _ ↦ ((hi i b).sub (hi j b)).const_mul (ℓ b))]
      simp only [hsum, c]

end
end MindFormal.CompanionAttention
