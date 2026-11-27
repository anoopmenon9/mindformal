import MindFormal.Equations.CompanionFoundations.Coefficients
import MindFormal.Tools.CompanionFoundations.MixedDifferences
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

/-- 04.1.4. The binary-mode specialization is included in this stronger held
comparison for arbitrary two attention arrays. All physical coordinates,
primary inputs, the shared gain and every incoming sender are retained. -/
@[clause "04.1" 4]
theorem result_04_1_4 (d : MindDriftData C n T Λ) (u q₀ q₁ : C → ℝ)
    (s : MindState C n T Λ) (i j : C) :
    assembledDrift d u q₁ s (.inl (i,j)) - assembledDrift d u q₀ s (.inl (i,j)) =
      (1-d.β) * d.presence (mindTrace s j) * gain d u s *
        (drive d u q₁ s i - drive d u q₀ s i) :=
  attention_relation_difference d u q₀ q₁ s i j

/-- 04.1.5. Attention changes neither the actual primary TD residual nor
the instantaneous III writer at a held physical state and input. This says
nothing about the later integral along the resulting different histories. -/
@[clause "04.1" 5]
theorem result_04_1_5 (d : MindDriftData C n T Λ) (u q₀ q₁ : C → ℝ)
    (s : MindState C n T Λ) (i : C) (b : Fin n) (a : T) :
    assembledDrift d u q₁ s (.inr (.inr (.inl (i,b,a)))) -
      assembledDrift d u q₀ s (.inr (.inr (.inl (i,b,a)))) = 0 :=
  attention_value_difference d u q₀ q₁ s i b a

/-- 04.3.1. II reads receiver drive minus the full self-including prediction
and the binding state, with exactly one common surprise gain. -/
@[clause "04.3" 1]
theorem result_04_3_1 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) :
    assembledDrift d u q s (.inl (i,j)) = gain d u s *
      ((1-d.β) * d.presence (mindTrace s j) * (drive d u q s i - prediction s i) +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)) :=
  relation_drift d u q s i j

section Instance
variable {N : ℕ} {J : Type*}

/-- 04.3.2. The III writer uses own presence and the shared full-horizon
primary TD residual; primary delivery is literally the declared restriction.
The canonical presence derivative and every value contributor are retained. -/
@[clause "04.3" 2]
theorem result_04_3_2 (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T) :
    assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a)))) =
      I.presence (mindTrace s i) * I.η b * I.response (assembledResidual I.drift u s a) b ∧
    I.drift.reward u = I.delivery (fun j ↦ u j.val) :=
  ⟨value_drift I.drift u q s i b a, instance_reward_primary I u⟩
end Instance

/-- 04.10.1. The common mechanism retains drive and gain. S1 and S2 keep
both source changes; S3 recovers drive under exactly its nonzero factors;
zero presence leaves the binding decay term. All are held coefficient
comparisons, with the complete II/III residual and no path clamping. -/
@[clause "04.10" 1]
theorem result_04_10_1 (d : MindDriftData C n T Λ) (u₀ u₁ q₀ q₁ : C → ℝ)
    (s : MindState C n T Λ) (i j : C) (a : T) (b : Fin n) :
    assembledDrift d u₀ q₀ s (.inl (i,j)) = gain d u₀ s *
      ((1-d.β) * d.presence (mindTrace s j) * (drive d u₀ q₀ s i - prediction s i) +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)) ∧
    assembledDrift d u₁ q₁ s (.inl (i,j)) - assembledDrift d u₀ q₀ s (.inl (i,j)) =
      (gain d u₁ s - gain d u₀ s) *
        ((1-d.β) * d.presence (mindTrace s j) * (drive d u₀ q₀ s i - prediction s i) +
          d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)) +
      gain d u₁ s * (1-d.β) * d.presence (mindTrace s j) *
        (drive d u₁ q₁ s i - drive d u₀ q₀ s i) ∧
    assembledDrift d u₁ q₁ s (.inr (.inr (.inl (i,b,a)))) -
      assembledDrift d u₀ q₀ s (.inr (.inr (.inl (i,b,a)))) =
      d.presence (mindTrace s i) * d.η b *
        (d.response (fun b ↦ assembledResidual d u₀ s a b +
          (d.reward u₁ b - d.reward u₀ b)) b - d.response (assembledResidual d u₀ s a) b) ∧
    (gain d u₀ s ≠ 0 → 1-d.β ≠ 0 → d.presence (mindTrace s j) ≠ 0 →
      drive d u₀ q₀ s i = prediction s i +
        (assembledDrift d u₀ q₀ s (.inl (i,j)) / gain d u₀ s -
          d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)) /
          ((1-d.β) * d.presence (mindTrace s j))) ∧
    (d.presence (mindTrace s j) = 0 → assembledDrift d u₀ q₀ s (.inl (i,j)) =
      -gain d u₀ s * d.β * mindActivity s i * mindRelation s i j) :=
  ⟨relation_drift d u₀ q₀ s i j, source_relation_difference d u₀ u₁ q₀ q₁ s i j,
    source_value_difference d u₀ u₁ q₀ q₁ s i a b,
    drive_from_relation d u₀ q₀ s i j, zero_presence_relation d u₀ q₀ s i j⟩

section Response
variable {ι : Type*}

/-- 04.1.6. Exact inversion for any declared coupled response table. The
sources are whole interventions; no simultaneous independent q pulses are
assumed. `mixedDifference` is the displayed alternating powerset sum. -/
@[clause "04.1" 6]
theorem result_04_1_6 (R : Finset ι → ℝ) (A : Finset ι) :
    R A = ∑ B ∈ A.powerset, mixedDifference R B :=
  mixedDifference_decomposition R A

/-- 04.1.7. Additivity is equivalent to vanishing every interaction of order
at least two. On an arbitrary finite product, zero rectangles at every
context equivalently give additive separation; no smoothness is required. -/
@[clause "04.1" 7]
theorem result_04_1_7 [Fintype ι] {X : ι → Type*}
    (R : Finset ι → ℝ) (S : (∀ i, X i) → ℝ) :
    (SourceAdditive R ↔ ∀ A, 2 ≤ A.card → mixedDifference R A = 0) ∧
    (ZeroRectangles S ↔ ∃ (c : ℝ) (f : (i : ι) → X i → ℝ),
      ∀ x, S x = c + ∑ i, f i (x i)) :=
  ⟨sourceAdditive_iff R, zeroRectangles_iff_separated S⟩
end Response
end
end MindFormal.CompanionFoundations
