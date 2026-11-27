/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.ProbeEnclosure
import MindFormal.Run.A699Shared.CalibratedInputTransfer

/-! The all-row coefficient calculation supplies the native G18 transfer. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

namespace ProbeData
variable (C : ProbeData E a H)

def refTarget (i : Fin (N a)) : ℝ := normalizedTarget (E.observed.member a).activity.σ
  (E.observed.member a).activity.g (fun j ↦ max (C.Istar j) 0) i

theorem refTarget_nonneg (i : Fin (N a)) : 0 ≤ C.refTarget i := le_max_right _ _

theorem δT_nonneg : 0 ≤ C.δT := by
  apply le_min (sub_nonneg.mpr (E.observed.member a).activity.g_lt_one.le)
  exact mul_nonneg (by have := (E.observed.member a).activity.σ_pos; positivity)
    (Finset.sum_nonneg fun j _ ↦ C.δI_nonneg j)

variable [Finite J] [DecidableEq J]

/-- No enclosure or event conclusion is supplied: the event is the one
constructed from the original native rows and the coefficient clearances. -/
theorem probability_bracket (i : Fin (N a)) {χ α b : ℝ} (j₀ : J)
    (hα : 0 < α) (hχ : Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ)
    (hc : NativeCalibration E a i χ α j₀) (hH : 0 < H)
    (hψ : ∀ z, (E.observed.member a).transform.ψ z = max z 0)
    (hb : 0 ≤ b) (hbpos : 0 < C.δT → 0 < b) :
    let d := (E.observed.member a).activity
    let l := calibratedLength d.ν χ (C.refTarget i) α
    let z := calibratedTransform d.ν χ (C.refTarget i) (min (C.xstar i) α)
    let εY := calibratedDistanceAllowance d.ν χ α C.δ₀ C.δT H b
    let εtot := min 1 (C.εenv + calibratedFailureAllowance d.ν χ α C.δT H b)
    max 0 (reflectedPassage H (l + εY) z - εtot) ≤
      μ.real {ω | ∃ t ≤ H, α ≤ activity E.observed a t ω i} ∧
    μ.real {ω | ∃ t ≤ H, α ≤ activity E.observed a t ω i} ≤
      min 1 (reflectedPassage H (max (l - εY) 0) z + εtot) := by
  obtain ⟨good, _, hmass, hinit, hg⟩ := C.input_event
  exact native_calibrated_input_bracket E a i j₀ hα hχ hc hH
    (by rw [C.lower]; rfl) (C.upper _) hψ C.Istar C.δI C.δI_nonneg
    (C.xstar_nonneg i) C.δ₀_nonneg hb hbpos good hmass
    (hg.mono fun ω hw hω ↦ ⟨hinit ω hω i, fun t ht ↦ (hw hω t ht).2.2.2⟩)

end ProbeData
end
end MindFormal.A716RecallConsumers
