/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.Preparation

/-! Primitive preparation bounds with the deterministic II/D4 identities
derived separately from the actual declared history. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

structure PreparationControls (a : A) (H : ℝ≥0)
    (reference : ℝ → MindState (Fin (N a)) (n a) (V a) (Λ a))
    (input : ℝ → Fin (N a) → ℝ) where
  actual_input : ∀ t ≤ H, ∀ ω, E.observed.input t ω a = input t
  attention : ∀ z, (E.observed.member a).reads.attention z = 0
  output : ∀ z, (E.observed.member a).reads.output z = 0
  attentionBar : 0 < (E.observed.member a).reads.attentionBar
  actionBar : 0 < (E.observed.member a).reads.actionBar
  emptyPulse : ∀ ω i, E.observed.pulseRemaining a ω i = 0
  lower : ∀ c, (E.normal.range a).lower c = if mindFloor c then some 0 else none
  upper : ∀ c, (E.normal.range a).upper c = none
  ref_integrable : IntervalIntegrable (referenceWriter E a input reference) volume 0 H
  (ε₀ Jprep Lprep : ℝ)
  ε₀_nonneg : 0 ≤ ε₀
  Jprep_nonneg : 0 ≤ Jprep
  Lprep_nonneg : 0 ≤ Lprep
  activity_residual : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
    |mindActivity (reference t) i - mindActivity (reference 0) i -
      ∫ s in (0 : ℝ)..t, referenceWriter E a input reference s (.inr (.inl i))| ≤ Jprep
  initial : ∀ ω, ‖memoryState E a 0 ω - reference 0 ∘ memoryIndex‖ ≤ ε₀
  face : MemoryIndex (Fin (N a)) (Λ a) → ℝ
  face_pos : ∀ c, 0 < face c
  varpi : MemoryIndex (Fin (N a)) (Λ a) → ℝ
  varpi_pos : ∀ c, 0 < varpi c
  cap : MemoryIndex (Fin (N a)) (Λ a) → ℝ
  cap_nonneg : ∀ c, 0 ≤ cap c
  energy : MemoryIndex (Fin (N a)) (Λ a) → ℝ≥0 → ℝ≥0∞
  energy_budget : ∀ c, (∫⁻ t in Ioc 0 H, energy c t
    ∂MathFin.ItoIntegralL2.timeMeasure) ≤ ENNReal.ofReal (cap c)
  clearance : ∀ t ∈ Icc (0 : ℝ) H, ∀ c,
    |reference t (memoryIndex c)| +
      2 * (ε₀ + ‖varpi‖ + Jprep) * Real.exp (2 * Lprep * H) < face c
  lipschitz : ∀ t ∈ Icc (0 : ℝ) H, ∀ s, PhysicalMindState s →
    (∀ c, |s (memoryIndex c)| ≤ face c) →
    ‖assembledDrift (E.observed.member a).drift (input t) 0 s ∘ memoryIndex -
      referenceWriter E a input reference t‖ ≤
        Lprep * ‖s ∘ memoryIndex - reference t ∘ memoryIndex‖
  energy_bound : ∀ t ≤ H, ∀ s, PhysicalMindState s →
    (∀ c, |s (memoryIndex c)| ≤ face c) → ∀ c,
    ∑' j, ‖(E.observed.member a).amplitude (s, input t, 0) (memoryIndex c) j‖ₑ ^ 2 ≤ energy c t

namespace PreparationControls
variable {E} {a : A} {H : ℝ≥0}
  {reference : ℝ → MindState (Fin (N a)) (n a) (V a) (Λ a)}
  {input : ℝ → Fin (N a) → ℝ}
  (P : PreparationControls E a H reference input)

def ofExact
    (hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, 0 ≤ mindActivity (reference t) i)
    (hW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j,
      mindRelation (reference t) i j = mindRelation (reference 0) i j +
        ∫ s in (0 : ℝ)..t, referenceWriter E a input reference s (.inl (i, j)))
    (hr : ∀ t ∈ Icc (0 : ℝ) H, ∀ i l,
      mindTrace (reference t) i l = mindTrace (reference 0) i l +
        ∫ s in (0 : ℝ)..t, referenceWriter E a input reference s (.inr (.inr (i, l)))) :
    PreparationData E a H where
  reference := reference
  input := input
  actual_input := P.actual_input
  attention := P.attention
  output := P.output
  attentionBar := P.attentionBar
  actionBar := P.actionBar
  emptyPulse := P.emptyPulse
  lower := P.lower
  upper := P.upper
  ref_integrable := P.ref_integrable
  activity_nonneg := hx
  relation := hW
  trace := hr
  ε₀ := P.ε₀
  Jprep := P.Jprep
  Lprep := P.Lprep
  ε₀_nonneg := P.ε₀_nonneg
  Jprep_nonneg := P.Jprep_nonneg
  Lprep_nonneg := P.Lprep_nonneg
  activity_residual := P.activity_residual
  initial := P.initial
  face := P.face
  face_pos := P.face_pos
  varpi := P.varpi
  varpi_pos := P.varpi_pos
  cap := P.cap
  cap_nonneg := P.cap_nonneg
  energy := P.energy
  energy_budget := P.energy_budget
  clearance := P.clearance
  lipschitz := P.lipschitz
  energy_bound := P.energy_bound

end PreparationControls
end
end MindFormal.A716RecallConsumers
