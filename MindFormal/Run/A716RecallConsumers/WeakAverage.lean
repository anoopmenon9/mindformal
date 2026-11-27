/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.FullAverage
import MindFormal.Tools.A716RecallConsumers.WeakMetric

/-! Full W/v average: the same actual learned-coordinate Jacobian criterion a.e. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open A699Shared

variable {C V Λ H : Type*} {n : ℕ} [Fintype C] [Fintype V] [Fintype Λ]
  [MeasurableSpace H] {d : MindDriftData C n V Λ}
  {U : Set (EuclideanSpace ℝ (LearnedIndex C n V))}

namespace FullAverageData
variable (A : FullAverageData (H := H) d U)

theorem weak_criterion (G : FixedMetric (EuclideanSpace ℝ (LearnedIndex C n V)))
    (hU : IsOpen U) (hsc : IsSimplyConnected U) (hb : LocallyLipschitzOn U A.native.mean) :
    (∃ F : EuclideanSpace ℝ (LearnedIndex C n V) → ℝ,
      ContDiffOn ℝ 1 F U ∧ ∀ z ∈ U,
        HasGradientAt F (-(G.map.symm (A.native.mean z))) z ∧
        A.native.mean z = -G.map (gradient F z)) ↔
      ∀ᵐ z ∂volume, z ∈ U → learnedMatrix (fderiv ℝ A.native.mean z) *
          learnedMatrix G.map.toContinuousLinearMap =
        learnedMatrix G.map.toContinuousLinearMap *
          (learnedMatrix (fderiv ℝ A.native.mean z)).transpose := by
  have hm := metric_weak_jacobian (μ := volume) G hU hsc hb
  constructor
  · rintro ⟨F, _, hF⟩
    filter_upwards [hm.mp ⟨F, fun z hz ↦ (hF z hz).1⟩] with z hz hzu
    exact (metric_matrix_iff G _).mp (hz hzu)
  · intro hmatrix
    have hc : ∀ᵐ z ∂volume, z ∈ U →
        (fderiv ℝ A.native.mean z).comp G.map.toContinuousLinearMap =
          G.map.toContinuousLinearMap.comp (fderiv ℝ A.native.mean z).adjoint :=
      hmatrix.mono fun z hz hzu ↦ (metric_matrix_iff G _).mpr (hz hzu)
    obtain ⟨F, hF⟩ := hm.mpr hc
    exact ⟨F, G.potential_contDiff hU hb.continuousOn hF,
      fun z hz ↦ ⟨hF z hz, G.potential_equation (hF z hz)⟩⟩

/-- The explicitly supplied ensemble remains a comparison. An actual
conditional interpretation separately supplies identification for every
claimed preparation/time and autonomous closure of those complete means. -/
structure ActualClosure (P : Type*) where
  preparation : P → ℝ → FullAverageData (H := H) d U
  conditionalMean : P → ℝ → EuclideanSpace ℝ (LearnedIndex C n V) →
    EuclideanSpace ℝ (LearnedIndex C n V)
  identification : ∀ p t z, z ∈ U → conditionalMean p t z = (preparation p t).native.mean z
  autonomous : ∀ p t z, z ∈ U → (preparation p t).native.mean z = A.native.mean z

theorem ActualClosure.closed {P : Type*} (K : A.ActualClosure P)
    (p : P) (t : ℝ) (z : EuclideanSpace ℝ (LearnedIndex C n V)) (hz : z ∈ U) :
    K.conditionalMean p t z = A.native.mean z :=
  (K.identification p t z hz).trans (K.autonomous p t z hz)

theorem ActualClosure.same_learned_state {P : Type*} (K : A.ActualClosure P)
    (p q : P) (t s : ℝ) (z : EuclideanSpace ℝ (LearnedIndex C n V)) (hz : z ∈ U) :
    K.conditionalMean p t z = K.conditionalMean q s z :=
  (ActualClosure.closed A K p t z hz).trans (ActualClosure.closed A K q s z hz).symm

end FullAverageData
end
end MindFormal.A716RecallConsumers
