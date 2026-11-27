/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A914PrimitiveLaw.PrimitiveLaw
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 8

/-! Uniqueness in law given the law of the primitives. Two presented complete
experiments of the same members and presentation, on any two grounds with
the usual conditions, whose primitives (entering state, both releases, live
pulses, presentation randomness and original source paths) have the same
joint law, have the same joint law of their whole paths and both native
records: each is the image of the one canonical run under its primitives. -/

namespace MindFormal.A914PrimitiveLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld
open scoped NNReal ENNReal

variable {A J : Type*} [Fintype A] [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] {Z : Type*} [MeasurableSpace Z]
  (memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J)
  (adm : ∀ a, HSInstanceAdmission (memb a))
  (P : Presentation A N (fun a ↦ (memb a).sensed) Z)

/-- The whole path and both native records of a complete experiment, as one random element. -/
def runCode {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 ‹_›}
    (r : ObservedContinuation μ ℱ A N n V Λ J) (ω : Ω) :
    NativePathSpace A N n V Λ × NativeWindowCode A N :=
  (r.pathCode ω, r.windowCode ω)

theorem measurable_runCode {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹_›} (r : ObservedContinuation μ ℱ A N n V Λ J) :
    Measurable (runCode r) :=
  r.measurable_pathCode.prodMk r.measurable_windowCode

/-- The law of the canonical run's path and records under the completed law of the primitives. -/
def canonLaw (ν : Measure (Primitives A N n V Λ Z J)) [IsProbabilityMeasure ν]
    (hBc : BrownianFiltration ν.completion (canonFiltration ν) (canonSource ν))
    (hph : ∀ᵐ x ∂ν, ∀ a, PhysicalMindState (x.1.1.1 a)) :
    Measure (NativePathSpace A N n V Λ × NativeWindowCode A N) :=
  ν.completion.map (runCode (canonRun memb adm P ν hBc hph).observed)

theorem canonLaw_congr {ν ν' : Measure (Primitives A N n V Λ Z J)} (h : ν = ν')
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hBc : BrownianFiltration ν.completion (canonFiltration ν) (canonSource ν))
    (hph : ∀ᵐ x ∂ν, ∀ a, PhysicalMindState (x.1.1.1 a))
    (hBc' : BrownianFiltration ν'.completion (canonFiltration ν') (canonSource ν'))
    (hph' : ∀ᵐ x ∂ν', ∀ a, PhysicalMindState (x.1.1.1 a)) :
    canonLaw memb adm P ν hBc hph = canonLaw memb adm P ν' hBc' hph' := by
  subst h
  rfl

section Actual
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {ζ : Ω → Z}

include hnull in
/-- **The law of a presented experiment's path and records is the canonical law.** -/
theorem law_eq_canonLaw (hP : Presented memb E P ζ) :
    μ.map (runCode E.observed) = canonLaw memb adm P (primLaw μ E ζ)
      (primLaw_brownian hnull hP.zeta) (primLaw_physical hnull hP.zeta) := by
  have hΦ := primitives_measurable (E := E) hnull hP.zeta
  have hMP : MeasurePreserving (toCanon (primLaw μ E ζ) (primitives E ζ)) μ
      (primLaw μ E ζ).completion :=
    measurePreserving_toCanon (primLaw μ E ζ) hnull hΦ rfl
  set Es := canonRun memb adm P (primLaw μ E ζ) (primLaw_brownian hnull hP.zeta)
    (primLaw_physical hnull hP.zeta)
  have hcode : runCode E.observed =ᵐ[μ]
      runCode Es.observed ∘ toCanon (primLaw μ E ζ) (primitives E ζ) := by
    filter_upwards [path_eq_canonRun memb adm P hnull hP] with ω h
    refine Prod.ext (funext fun a ↦ ContinuousMap.ext fun t ↦ h.1 a t) ?_
    funext k a c j
    change (E.observed.records k ω a c).val.val j = (Es.observed.records k _ a c).val.val j
    rw [h.2 k a]
  rw [Measure.map_congr hcode, ← Measure.map_map (measurable_runCode Es.observed)
    hMP.measurable, hMP.map_eq]
  rfl

end Actual

include adm in
/-- **Uniqueness in law given the entering distribution.** Two complete experiments of the
same members and presentation, on any two grounds with the usual conditions, whose primitives
have one joint law, have one joint law of their whole paths and both native records. -/
theorem law_unique {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {ℱ₁ : Filtration ℝ≥0 ‹MeasurableSpace Ω₁›} {ℱ₂ : Filtration ℝ≥0 ‹MeasurableSpace Ω₂›}
    [ℱ₁.IsRightContinuous] [ℱ₂.IsRightContinuous]
    {B₁ : J → ℝ≥0 → Ω₁ → ℝ} {B₂ : J → ℝ≥0 → Ω₂ → ℝ}
    {hB₁ : BrownianFiltration μ₁ ℱ₁ B₁} {hB₂ : BrownianFiltration μ₂ ℱ₂ B₂}
    (hnull₁ : ∀ s : Set Ω₁, μ₁ s = 0 → MeasurableSet[ℱ₁ 0] s)
    (hnull₂ : ∀ s : Set Ω₂, μ₂ s = 0 → MeasurableSet[ℱ₂ 0] s)
    {E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₁}
    {E₂ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₂}
    {ζ₁ : Ω₁ → Z} {ζ₂ : Ω₂ → Z} (hP₁ : Presented memb E₁ P ζ₁) (hP₂ : Presented memb E₂ P ζ₂)
    (hlaw : primLaw μ₁ E₁ ζ₁ = primLaw μ₂ E₂ ζ₂) :
    μ₁.map (runCode E₁.observed) = μ₂.map (runCode E₂.observed) := by
  rw [law_eq_canonLaw memb adm P hnull₁ hP₁, law_eq_canonLaw memb adm P hnull₂ hP₂]
  exact canonLaw_congr memb adm P hlaw _ _ _ _

end
end MindFormal.A914PrimitiveLaw
