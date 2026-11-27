/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.AEMeasurable

set_option linter.style.header false

/-! A continuous family of solutions on a completed probability ground has a jointly Borel
representative on the raw ground. The exceptional event can be chosen independently of the
parameter by taking a representative of the entire continuous map. -/

namespace MindFormal.A1553NativeStopping
open MeasureTheory Filter

variable {Ω Θ Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [TopologicalSpace Θ] [SecondCountableTopology Θ] [LocallyCompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [TopologicalSpace Y] [SecondCountableTopology Y] [RegularSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace Θ] [BorelSpace Θ] in
/-- One Borel representative works on a common event for every starting parameter. -/
theorem exists_borelFlow {g : Θ → NullMeasurableSpace Ω μ → Y}
    (hm : ∀ θ, Measurable (g θ)) (hc : ∀ ω, Continuous fun θ ↦ g θ ω) :
    ∃ F : Ω → C(Θ, Y), Measurable F ∧
      ∀ᵐ ω ∂μ, ∀ θ, F ω θ = g θ ω := by
  let f : Ω → C(Θ, Y) := fun ω ↦ ⟨fun θ ↦ g θ ω, hc ω⟩
  have hf : Measurable (fun ω : NullMeasurableSpace Ω μ ↦ f ω) :=
    ContinuousMap.measurable_iff_eval.2 hm
  have hn : NullMeasurable f μ := hf
  obtain ⟨F, hF, hEq⟩ := hn.aemeasurable
  exact ⟨F, hF, hEq.mono fun ω h θ ↦ congrArg (fun u : C(Θ, Y) ↦ u θ) h.symm⟩

omit [SecondCountableTopology Y] in
/-- Joint evaluation also permits parameters carried by the stopped state. -/
theorem measurable_borelFlow_eval {F : Ω → C(Θ, Y)} (hF : Measurable F) :
    Measurable (fun x : Θ × Ω ↦ F x.2 x.1) :=
  continuous_eval.measurable.comp ((hF.comp measurable_snd).prodMk measurable_fst)

end MindFormal.A1553NativeStopping
