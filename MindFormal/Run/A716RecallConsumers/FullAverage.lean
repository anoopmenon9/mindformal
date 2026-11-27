/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A699Shared.ConditionalAverage
import MindFormal.Tools.A716RecallConsumers.LearnedMatrix

/-! Complete II–III averages with every existing learned coordinate. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped BigOperators
open A699Shared

variable {C V Λ H : Type*} {n : ℕ} [Fintype C] [Fintype V] [Fintype Λ]
  [MeasurableSpace H] {d : MindDriftData C n V Λ}
  {U : Set (EuclideanSpace ℝ (LearnedIndex C n V))}

structure FullAverageData (d : MindDriftData C n V Λ)
    (U : Set (EuclideanSpace ℝ (LearnedIndex C n V))) where
  hidden : EuclideanSpace ℝ (LearnedIndex C n V) → H → MindState C n V Λ
  input : EuclideanSpace ℝ (LearnedIndex C n V) → H → C → ℝ
  mode : EuclideanSpace ℝ (LearnedIndex C n V) → H → C → ℝ
  ensemble : EuclideanSpace ℝ (LearnedIndex C n V) → Measure H
  probability : ∀ z ∈ U, IsProbabilityMeasure (ensemble z)
  integrable : ∀ z ∈ U, ∀ j, Integrable (fun h ↦
    assembledDrift d (input z h) (mode z h) (stateAtLearned z (hidden z h))
      (learnedIndex j)) (ensemble z)

namespace FullAverageData
variable (A : FullAverageData (H := H) d U)

def native : NativeAverage (H := H) (LearnedIndex C n V) d U where
  index := learnedIndex
  state z h := stateAtLearned z (A.hidden z h)
  input := A.input
  mode := A.mode
  ensemble := A.ensemble
  probability := A.probability
  coordinates z _ h j := by cases j <;> rfl
  integrable := A.integrable

theorem mean_full (z : EuclideanSpace ℝ (LearnedIndex C n V)) (j : LearnedIndex C n V) :
    A.native.mean z j = ∫ h, assembledDrift d (A.input z h) (A.mode z h)
      (stateAtLearned z (A.hidden z h)) (learnedIndex j) ∂A.ensemble z := rfl

theorem smooth_criterion (G : FixedMetric (EuclideanSpace ℝ (LearnedIndex C n V)))
    (hU : IsOpen U) (hsc : IsSimplyConnected U) (hb : ContDiffOn ℝ 1 A.native.mean U) :
    (∃ F : EuclideanSpace ℝ (LearnedIndex C n V) → ℝ,
      ContDiffOn ℝ 1 F U ∧ ∀ z ∈ U,
        HasGradientAt F (-(G.map.symm (A.native.mean z))) z ∧
        A.native.mean z = -G.map (gradient F z)) ↔
      ∀ z ∈ U, learnedMatrix (fderiv ℝ A.native.mean z) *
          learnedMatrix G.map.toContinuousLinearMap =
        learnedMatrix G.map.toContinuousLinearMap *
          (learnedMatrix (fderiv ℝ A.native.mean z)).transpose := by
  have hd := hb.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  constructor
  · rintro ⟨F, _, hF⟩ z hz
    exact (metric_matrix_iff G _).mp
      ((A.native.metric_jacobian G hU hsc hd).mp ⟨F, fun y hy ↦ (hF y hy).1⟩ z hz)
  · intro hm
    obtain ⟨F, hF⟩ := (A.native.metric_jacobian G hU hsc hd).mpr
      (fun z hz ↦ (metric_matrix_iff G _).mpr (hm z hz))
    exact ⟨F, G.potential_contDiff hU hb.continuousOn hF,
      fun z hz ↦ ⟨hF z hz, G.potential_equation (hF z hz)⟩⟩

theorem periods_criterion (G : FixedMetric (EuclideanSpace ℝ (LearnedIndex C n V)))
    (hU : IsOpen U) (hc : IsConnected U) (hb : ContinuousOn A.native.mean U) :
    (∃ F : EuclideanSpace ℝ (LearnedIndex C n V) → ℝ, ∀ z ∈ U,
      HasGradientAt F (-(G.map.symm (A.native.mean z))) z) ↔
      ZeroPeriods U (G.form A.native.mean) := A.native.metric_periods G hU hc hb

end FullAverageData
end
end MindFormal.A716RecallConsumers
