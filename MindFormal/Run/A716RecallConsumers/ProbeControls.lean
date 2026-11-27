/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.ProbeTransfer
import MindFormal.Run.A716RecallConsumers.Memory

/-! Primitive probe controls, before the preparation supplies its entry event. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Every supplied field is a declared coefficient, initial nominal state,
world input, native read rule, proposed face or loading bound. Entry errors
and their event are supplied only to the internal constructor below. -/
structure ProbeControls (a : A) (H : ℝ≥0)
    (star : MindState (Fin (N a)) (n a) (V a) (Λ a)) (δ : ℝ) where
  coefficients : RecallCoefficients (E.observed.member a).drift
  drive : Fin (N a) → ℝ
  xstar_nonneg : ∀ i, 0 ≤ mindActivity star i
  rstar_nonneg : ∀ i l, 0 ≤ mindTrace star i l
  input : ∀ t ≤ H, ∀ ω, E.observed.input t ω a = drive
  attention : ∀ z, (E.observed.member a).reads.attention z = 0
  output : ∀ z, (E.observed.member a).reads.output z = 0
  attentionBar : 0 < (E.observed.member a).reads.attentionBar
  actionBar : 0 < (E.observed.member a).reads.actionBar
  emptyPulse : ∀ ω i, E.observed.pulseRemaining a ω i = 0
  lower : ∀ c, (E.normal.range a).lower c = if mindFloor c then some 0 else none
  upper : ∀ c, (E.normal.range a).upper c = none
  δ_nonneg : 0 ≤ δ
  (X RW : ℝ)
  X_pos : 0 < X
  RW_pos : 0 < RW
  varpi : ProbeIndex (Fin (N a)) → ℝ
  varpi_pos : ∀ c, 0 < varpi c
  cap : ProbeIndex (Fin (N a)) → ℝ
  cap_nonneg : ∀ c, 0 ≤ cap c
  energy : ProbeIndex (Fin (N a)) → ℝ≥0 → ℝ≥0∞
  energy_budget : ∀ c, (∫⁻ t in Ioc 0 H, energy c t
    ∂MathFin.ItoIntegralL2.timeMeasure) ≤ ENNReal.ofReal (cap c)
  activity_close : ∀ i, max (mindActivity star i + δ) (1 - (E.observed.member a).activity.g) +
    2 * varpi (.inr i) < X
  writer_close : ∀ i j,
    let R := fun l ↦ max X (‖fun k ↦ mindTrace star k l‖ + δ)
    let W := ‖fun p : Fin (N a) × Fin (N a) ↦ mindRelation star p.1 p.2‖ + RW
    let P := ∑ l, coefficients.presenceWeight l * R l
    let KW := coefficients.M * ((1 - (E.observed.member a).drift.β) * P *
      (‖drive‖ + N a * W * X) + (E.observed.member a).drift.β * X * (P + W))
    δ + KW * H + varpi (.inl (i,j)) < RW
  energy_bound : ∀ t ≤ H, ∀ s, PhysicalMindState s →
    (∀ i, mindActivity s i ≤ X) →
    (∀ i j, |mindRelation s i j - mindRelation star i j| ≤ RW) →
    (∀ i l, mindTrace s i l ≤ max X (‖fun k ↦ mindTrace star k l‖ + δ)) →
    ∀ c, ∑' j, ‖(E.observed.member a).amplitude (s, drive, 0) (probeIndex c) j‖ₑ ^ 2 ≤ energy c t

namespace ProbeControls
variable {E} {a : A} {H : ℝ≥0}
  {star : MindState (Fin (N a)) (n a) (V a) (Λ a)} {δ : ℝ}
  (C : ProbeControls E a H star δ)

/-- Internal construction from a previously derived joint W/x/r error.
The public prepared consumer constructs this event from the native preparation. -/
def ofEntry (entry : Set Ω) (hm : MeasurableSet entry) (ε : ℝ)
    (hμ : 1 - ε ≤ μ.real entry)
    (he : ∀ ω ∈ entry, ‖memoryState E a 0 ω - star ∘ memoryIndex‖ ≤ δ) :
    ProbeData E a H where
  coefficients := C.coefficients
  Wstar := mindRelation star
  xstar := mindActivity star
  rstar := mindTrace star
  drive := C.drive
  xstar_nonneg := C.xstar_nonneg
  rstar_nonneg := C.rstar_nonneg
  input := C.input
  attention := C.attention
  output := C.output
  attentionBar := C.attentionBar
  actionBar := C.actionBar
  emptyPulse := C.emptyPulse
  lower := C.lower
  upper := C.upper
  δ₀ := δ
  δ₀_nonneg := C.δ_nonneg
  X := C.X
  RW := C.RW
  X_pos := C.X_pos
  RW_pos := C.RW_pos
  varpi := C.varpi
  varpi_pos := C.varpi_pos
  cap := C.cap
  cap_nonneg := C.cap_nonneg
  energy := C.energy
  energy_budget := C.energy_budget
  entry := entry
  entry_measurable := hm
  εentry := ε
  entry_mass := hμ
  initial_x := fun ω hω i ↦
    (norm_le_pi_norm (memoryState E a 0 ω - star ∘ memoryIndex) (.inr (.inl i))).trans (he ω hω)
  initial_W := fun ω hω i j ↦
    (norm_le_pi_norm (memoryState E a 0 ω - star ∘ memoryIndex) (.inl (i,j))).trans (he ω hω)
  initial_r := fun ω hω i l ↦
    (norm_le_pi_norm (memoryState E a 0 ω - star ∘ memoryIndex) (.inr (.inr (i,l)))).trans (he ω hω)
  activity_close := C.activity_close
  writer_close := C.writer_close
  energy_bound := C.energy_bound

end ProbeControls
end
end MindFormal.A716RecallConsumers
