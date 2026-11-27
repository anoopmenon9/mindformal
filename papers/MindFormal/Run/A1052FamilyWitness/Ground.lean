/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1052FamilyWitness.PreparedGround
import MindFormal.Run.Ground
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1052FamilyWitness.Prepared
noncomputable section
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open MindFormal.A914PrimitiveLaw
variable {A I : Type*} [MeasurableSpace A] [TopologicalSpace A] [BorelSpace A]
  [SecondCountableTopology A] [MetrizableSpace A] [Inhabited A] [Fintype I]

abbrev Samples (μ₀ : Measure A) :=
  NullMeasurableSpace (GroundSpace A I) (groundMeasure (I := I) μ₀)

def equationGround (μ₀ : Measure A) [IsProbabilityMeasure μ₀] :
    EquationGround (Samples (I := I) μ₀) I where
  μ := (groundMeasure (I := I) μ₀).completion
  probability := inferInstance
  filtration := augFiltration (groundMeasure (I := I) μ₀) (groundFiltration A I)
  brownian j t ω := groundSource j t (ofCompl (groundMeasure (I := I) μ₀) ω)
  isBrownian := (aug_brownian (groundBrownian (I := I) μ₀)).brownian
  adapted := (aug_brownian (groundBrownian (I := I) μ₀)).adapted
  joint_independent := (aug_brownian (groundBrownian (I := I) μ₀)).joint_independent
  future_independent := (aug_brownian (groundBrownian (I := I) μ₀)).future_independent

theorem completed (μ₀ : Measure A) [IsProbabilityMeasure μ₀] :
    CompletedEquationGround (equationGround (I := I) μ₀) :=
  fun S hS ↦ aug_null S hS

def preparation (μ₀ : Measure A) (ω : Samples (I := I) μ₀) : A :=
  (ofCompl (groundMeasure (I := I) μ₀) ω).1

theorem preparation_zero (μ₀ : Measure A) [IsProbabilityMeasure μ₀] :
    Measurable[(equationGround (I := I) μ₀).filtration 0] (preparation (I := I) μ₀) := by
  have h := (measurable_prep (A := A) (I := I)).comp
    (A897RecallCompletion.pull_measurable
      (measurePreserving_ofCompl (μ := groundMeasure (I := I) μ₀)).measurable 0)
  exact h.mono (compl_le_aug 0) le_rfl

theorem preparation_measurable (μ₀ : Measure A) [IsProbabilityMeasure μ₀] :
    Measurable (preparation (I := I) μ₀) :=
  (preparation_zero μ₀).mono ((equationGround (I := I) μ₀).filtration.le 0) le_rfl

theorem preparation_law (μ₀ : Measure A) [IsProbabilityMeasure μ₀] :
    MeasurePreserving (preparation (I := I) μ₀) (equationGround (I := I) μ₀).μ μ₀ := by
  refine ⟨preparation_measurable μ₀,?_⟩
  change (groundMeasure (I := I) μ₀).completion.map
    (Prod.fst ∘ ofCompl (groundMeasure (I := I) μ₀)) = μ₀
  rw [← Measure.map_map measurable_fst measurable_ofCompl,
    (measurePreserving_ofCompl (μ := groundMeasure (I := I) μ₀)).map_eq, map_prep]

end
end MindFormal.A1052FamilyWitness.Prepared
