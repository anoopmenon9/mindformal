/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.WeakAverage
import MindFormal.Tools.A716RecallConsumers.LandscapeMetric
import MindTag

/-! L717 / 12.22.2: closure and full W/v integrability, at both printed regularities. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open A699Shared

variable {C V Λ H : Type*} {n : ℕ} [Fintype C] [Fintype V] [Fintype Λ]
  [MeasurableSpace H] {d : MindDriftData C n V Λ}
  {U : Set (EuclideanSpace ℝ (LearnedIndex C n V))}

local notation "Z" => EuclideanSpace ℝ (LearnedIndex C n V)

def LandscapePotential (A : FullAverageData (H := H) d U) (G : FixedMetric Z) : Prop :=
  ∃ F : Z → ℝ, ContDiffOn ℝ 1 F U ∧ ∀ z ∈ U,
    HasGradientAt F (-(G.map.symm (A.native.mean z))) z ∧ A.native.mean z = -G.map (gradient F z)

def EuclideanPotential (A : FullAverageData (H := H) d U) : Prop :=
  ∃ F : Z → ℝ, ContDiffOn ℝ 1 F U ∧ ∀ z ∈ U,
    HasGradientAt F (-A.native.mean z) z ∧ A.native.mean z = -gradient F z

/-- The comparison mean and every conditional interpretation retain all
II–III coordinates and their ensemble dependence. Each regularity branch
has its own hypotheses on the entire domain. -/
structure FullLandscape (A : FullAverageData (H := H) d U) : Prop where
  mean_all : ∀ z j, A.native.mean z j = ∫ h,
    assembledDrift d (A.input z h) (A.mode z h)
      (stateAtLearned z (A.hidden z h)) (learnedIndex j) ∂A.ensemble z
  actual_closed : ∀ (P : Type*) (K : A.ActualClosure P) p t z, z ∈ U →
    K.conditionalMean p t z = A.native.mean z
  same_state : ∀ (P : Type*) (K : A.ActualClosure P) p q t s z, z ∈ U →
    K.conditionalMean p t z = K.conditionalMean q s z
  smooth : ∀ (G : Z →L[ℝ] Z) (hs : G.IsSymmetric)
    (hp : ∀ z : Z, z ≠ 0 → 0 < inner ℝ z (G z)),
    IsOpen U → IsSimplyConnected U → ContDiffOn ℝ 1 A.native.mean U →
      (LandscapePotential A (FixedMetric.ofPositive G hs hp) ↔
        ∀ z ∈ U, learnedMatrix (fderiv ℝ A.native.mean z) * learnedMatrix G =
          learnedMatrix G * (learnedMatrix (fderiv ℝ A.native.mean z)).transpose)
  weak : ∀ (G : Z →L[ℝ] Z) (hs : G.IsSymmetric)
    (hp : ∀ z : Z, z ≠ 0 → 0 < inner ℝ z (G z)),
    IsOpen U → IsSimplyConnected U → LocallyLipschitzOn U A.native.mean →
      (LandscapePotential A (FixedMetric.ofPositive G hs hp) ↔
        ∀ᵐ z ∂volume, z ∈ U → learnedMatrix (fderiv ℝ A.native.mean z) * learnedMatrix G =
          learnedMatrix G * (learnedMatrix (fderiv ℝ A.native.mean z)).transpose)
  euclidean_smooth : IsOpen U → IsSimplyConnected U → ContDiffOn ℝ 1 A.native.mean U →
    (EuclideanPotential A ↔ ∀ z ∈ U,
      learnedMatrix (fderiv ℝ A.native.mean z) =
        (learnedMatrix (fderiv ℝ A.native.mean z)).transpose)
  euclidean_weak : IsOpen U → IsSimplyConnected U → LocallyLipschitzOn U A.native.mean →
    (EuclideanPotential A ↔ ∀ᵐ z ∂volume, z ∈ U →
      learnedMatrix (fderiv ℝ A.native.mean z) =
        (learnedMatrix (fderiv ℝ A.native.mean z)).transpose)
  descent : ∀ (G : FixedMetric Z) (F : Z → ℝ),
    (∀ z ∈ U, HasGradientAt F (-(G.map.symm (A.native.mean z))) z) →
    ∀ (w : ℝ → Z) (t : ℝ), w t ∈ U → HasDerivAt w (A.native.mean (w t)) t →
      HasDerivAt (F ∘ w) (-inner ℝ (gradient F (w t)) (G.map (gradient F (w t)))) t ∧
        -inner ℝ (gradient F (w t)) (G.map (gradient F (w t))) ≤ 0
  periods : ∀ (G : FixedMetric Z), IsOpen U → IsConnected U → ContinuousOn A.native.mean U →
    ((∃ F : Z → ℝ, ∀ z ∈ U, HasGradientAt F (-(G.map.symm (A.native.mean z))) z) ↔
      ZeroPeriods U (G.form A.native.mean))

/-- P: `b` is the complete literal II–III integral over the specified
`π_Z`, with every existing W/v coordinate. This is an explicitly supplied
averaging comparison. Actual conditional use separately supplies the
identification and autonomous closure in `ActualClosure`, for all claimed
preparations and times; those facts are not consequences of the equations.
H: a fixed SPD operator is specified by symmetry and positivity; its inverse
is constructed. The smooth branch has a C¹ complete mean. The weaker branch
has only local Lipschitz regularity and a.e. derivative symmetry. Both use
the whole simply connected OPEN domain, without convexity. The complete
mean, including `π_Z` and all coefficient/cross-block dependence, is differentiated.
C: both directions of the actual matrix criterion, C¹ potential and drift
equation, the identity-metric criterion, and the nonpositive derivative
along a supplied closed-average solution. Holes require zero periods.
Discontinuous event averages still require full line integrals and compatible
branch potentials; separate interior curl tests are insufficient. No claim
of stochastic reversibility, minimizers, mean trajectories or lesson commutation. -/
@[clause "12.22" 2]
theorem result_12_22_2_L717 (A : FullAverageData (H := H) d U) : FullLandscape A := by
  classical
  refine ⟨A.mean_full, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P K p t z hz
    exact FullAverageData.ActualClosure.closed A K p t z hz
  · intro P K p q t s z hz
    exact FullAverageData.ActualClosure.same_learned_state A K p q t s z hz
  · intro G hs hp hU hsc hb
    exact A.smooth_criterion (FixedMetric.ofPositive G hs hp) hU hsc hb
  · intro G hs hp hU hsc hb
    exact A.weak_criterion (FixedMetric.ofPositive G hs hp) hU hsc hb
  · intro hU hsc hb
    simpa only [EuclideanPotential, identityMetric_inverse_apply, identityMetric_apply,
      identityMetric_map, learnedMatrix_id, Matrix.mul_one, Matrix.one_mul] using
      A.smooth_criterion (identityMetric Z) hU hsc hb
  · intro hU hsc hb
    simpa only [EuclideanPotential, identityMetric_inverse_apply, identityMetric_apply,
      identityMetric_map, learnedMatrix_id, Matrix.mul_one, Matrix.one_mul] using
      A.weak_criterion (identityMetric Z) hU hsc hb
  · intro G F hF w t hwt hw
    exact landscape_descent G hF hwt hw
  · intro G hU hc hb
    exact A.periods_criterion G hU hc hb

end
end MindFormal.A716RecallConsumers
