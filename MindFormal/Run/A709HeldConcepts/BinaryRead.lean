import MindFormal.Run.A709HeldConcepts.NormRace
import MindFormal.Run.A709HeldConcepts.PreparedRead
import MindFormal.Tools.A699Shared.HeldBias
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Only primitive matched binary-comparison holds; no winning mass,
probability ordering, Brownian replacement or boundary is a field. -/
structure BinaryComparison
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (concept : Fin 2 → Fin (N a)) (P : PreparedRead E a) where
  noise : ℝ
  noise_pos : 0 < noise
  horizon : ℝ≥0
  horizon_pos : 0 < horizon
  norm : ∀ j, ActivityNormHold E a (concept j) noise horizon
  independent : iIndepFun
    (fun j ↦ apertureNoisePath E a (concept j) noise_pos horizon (norm j)) μ
  floor : ∀ j, (E.normal.range a).lower (.inr (.inl (concept j))) = some 0
  upper_wall : ∀ j, (E.normal.range a).upper (.inr (.inl (concept j))) = none
  start : ℝ
  threshold : ℝ
  start_nonneg : 0 ≤ start
  subthreshold : start < threshold
  initial : ∀ᵐ ω ∂μ, ∀ j, activity E.observed a 0 ω (concept j) = start
  target_hold : ∀ᵐ ω ∂μ, ∀ j, ∀ s ≤ horizon,
    target E.observed a s ω (concept j) = P.clippedTarget (concept j)
  priority : Fin 2 → Fin 1 → Bool

/-- The additionally declared common unclipped ReLU branch. It concerns
the actual transform and evaluated raw inputs in the complete pool. -/
structure UnclippedReLU
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (concept : Fin 2 → Fin (N a)) (P : PreparedRead E a) where
  relu : ∀ x, (E.observed.member a).transform.ψ x = max x 0
  raw_nonneg : ∀ j, 0 ≤ P.raw (concept j)
  share_unclipped : ∀ j, (E.observed.member a).activity.g ≤
    P.raw (concept j) / P.completePool

namespace UnclippedReLU
variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {concept : Fin 2 → Fin (N a)} {P : PreparedRead E a}
  (U : UnclippedReLU E a concept P)
include U

omit [Fintype J] in
theorem target_eq (j : Fin 2) : P.clippedTarget (concept j) =
    P.raw (concept j) / P.completePool - (E.observed.member a).activity.g := by
  have hj : P.useful (concept j) = P.raw (concept j) := by
    change (E.observed.member a).transform.ψ (P.raw (concept j)) = _
    rw [U.relu, max_eq_left (U.raw_nonneg j)]
  change max (P.useful (concept j) / P.completePool - _) 0 = _
  rw [hj, max_eq_left (sub_nonneg.mpr (U.share_unclipped j))]

omit [Fintype J] in
theorem raw_signs :
    (P.clippedTarget (concept 0) < P.clippedTarget (concept 1) ↔
      0 < P.raw (concept 1) - P.raw (concept 0)) ∧
    (P.clippedTarget (concept 0) = P.clippedTarget (concept 1) ↔
      P.raw (concept 1) - P.raw (concept 0) = 0) ∧
    (P.clippedTarget (concept 1) < P.clippedTarget (concept 0) ↔
      P.raw (concept 1) - P.raw (concept 0) < 0) := by
  rw [U.target_eq 0, U.target_eq 1]
  have hp := P.completePool_pos
  constructor
  · rw [sub_lt_sub_iff_right, div_lt_div_iff_of_pos_right hp, sub_pos]
  constructor
  · rw [sub_left_inj, div_left_inj' hp.ne', sub_eq_zero, eq_comm]
  · rw [sub_lt_sub_iff_right, div_lt_div_iff_of_pos_right hp, sub_neg]

end UnclippedReLU

namespace BinaryComparison
variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {concept : Fin 2 → Fin (N a)} {P : PreparedRead E a}
  (Q : BinaryComparison E a concept P)

def mass : Fin 2 → ℝ := nativeRaceMass E a concept Q.horizon Q.threshold Q.priority
def bias : ℝ := 2 * Q.mass 1 / (Q.mass 0 + Q.mass 1) - 1

theorem signs :
    0 < Q.mass 0 + Q.mass 1 ∧
    (0 < Q.bias ↔ P.clippedTarget (concept 0) < P.clippedTarget (concept 1)) ∧
    (Q.bias = 0 ↔ P.clippedTarget (concept 0) = P.clippedTarget (concept 1)) ∧
    (Q.bias < 0 ↔ P.clippedTarget (concept 1) < P.clippedTarget (concept 0)) := by
  let T := fun j ↦ P.clippedTarget (concept j)
  let hR := copyBrownian (I := Fin 2)
    (apertureNoise_brownian E a (concept 0) Q.noise_pos Q.horizon (Q.norm 0))
    (apertureNoise_measurable E a (concept 0) Q.noise_pos Q.horizon (Q.norm 0))
  have he := native_norm_race_mass E a concept Q.noise_pos Q.horizon Q.norm
    Q.independent Q.floor Q.upper_wall Q.start_nonneg Q.subthreshold Q.initial T Q.target_hold
  have hp j : Q.mass j = heldRaceProbability hR (nativeRate E a) Q.noise Q.horizon
      Q.start Q.threshold T j := he Q.priority j
  dsimp only [bias]
  rw [hp 0, hp 1]
  exact held_binary_bias hR (E.observed.member a).activity.ν_pos Q.noise_pos
    Q.horizon_pos Q.start_nonneg Q.subthreshold T

theorem raw_signs (U : UnclippedReLU E a concept P) :
    (0 < Q.bias ↔ 0 < P.raw (concept 1) - P.raw (concept 0)) ∧
    (Q.bias = 0 ↔ P.raw (concept 1) - P.raw (concept 0) = 0) ∧
    (Q.bias < 0 ↔ P.raw (concept 1) - P.raw (concept 0) < 0) := by
  exact ⟨Q.signs.2.1.trans U.raw_signs.1,
    Q.signs.2.2.1.trans U.raw_signs.2.1, Q.signs.2.2.2.trans U.raw_signs.2.2⟩

end BinaryComparison
end
end MindFormal.A709HeldConcepts
