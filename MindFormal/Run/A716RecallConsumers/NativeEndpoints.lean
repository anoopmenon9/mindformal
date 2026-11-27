/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.PreparedProbe

/-! Endpoint branches need no positive-duration box certificate. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativeRecall (a : A) (s H : ℝ≥0) (i : Fin (N a)) (α : ℝ) : ℝ :=
  μ.real {ω | ∃ t ≤ H, α ≤ activity E.observed a (s + t) ω i}

theorem nativeRecall_zero (a : A) (s H : ℝ≥0) (i : Fin (N a)) :
    nativeRecall E a s H i 0 = 1 := by
  have he : {ω | ∃ t ≤ H, (0 : ℝ) ≤ activity E.observed a (s + t) ω i} =ᵐ[μ] univ := by
    filter_upwards [E.observed.physical] with ω hp
    apply propext
    change (∃ t ≤ H, (0 : ℝ) ≤ activity E.observed a (s + t) ω i) ↔ True
    simp only [iff_true]
    exact ⟨0, bot_le, by simpa only [activity, add_zero] using (hp a s).1 i⟩
  exact (measureReal_congr he).trans probReal_univ

theorem nativeRecall_deadline_zero (a : A) (s : ℝ≥0) (i : Fin (N a)) (α : ℝ) :
    nativeRecall E a s 0 i α = μ.real {ω | α ≤ activity E.observed a s ω i} := by
  unfold nativeRecall
  apply congrArg μ.real
  ext ω
  simp only [mem_ofPred_eq, nonpos_iff_eq_zero, exists_eq_left, add_zero]

theorem nativeRecall_aware (a : A) (s H : ℝ≥0) (i : Fin (N a)) {α : ℝ}
    (h : ∀ᵐ ω ∂μ, α ≤ activity E.observed a s ω i) :
    nativeRecall E a s H i α = 1 := by
  have he : {ω | ∃ t ≤ H, α ≤ activity E.observed a (s + t) ω i} =ᵐ[μ] univ := by
    filter_upwards [h] with ω hω
    apply propext
    change (∃ t ≤ H, α ≤ activity E.observed a (s + t) ω i) ↔ True
    simp only [iff_true]
    exact ⟨0, bot_le, by simpa only [add_zero] using hω⟩
  exact (measureReal_congr he).trans probReal_univ

theorem preparation_zero_entry [Finite J] {a : A}
    (r : ℝ → MindState (Fin (N a)) (n a) (V a) (Λ a)) {ε : ℝ}
    (h : ∀ ω, ‖memoryState E a 0 ω - r 0 ∘ memoryIndex‖ ≤ ε) :
    ∀ ω, ‖memoryState (elapsedExperiment E 0) a 0 ω - r 0 ∘ memoryIndex‖ ≤ ε := by
  simpa only [memoryState, elapsedExperiment_path, zero_add] using h

end
end MindFormal.A716RecallConsumers
