import MindFormal.Run.A709HeldConcepts.NormRaceAtoms
set_option linter.style.header false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal ENNReal
variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def indexedNativeTimes (a : A) (concept : I → Fin (N a)) (H : ℝ≥0) (α : ℝ) :
    I → Ω → ℝ≥0∞ :=
  fun i ω ↦ compactFirstHit H.coe_nonneg α (nativeActivityPath E a (concept i) H ω)

def indexedNativeMass (a : A) (concept : I → Fin (N a)) (H : ℝ≥0) (α : ℝ)
    (priority : I → I → Bool) (i : I) : ℝ :=
  μ.real (indexedRaceEvent (indexedNativeTimes E a concept H α) i H priority)

theorem native_indexed_mass {m : ℕ} (e : Fin (m + 1) ≃ I)
    (a : A) (concept : I → Fin (N a)) (H : ℝ≥0) (α : ℝ)
    (priority : I → I → Bool) (i : Fin (m + 1)) :
    indexedNativeMass E a concept H α priority (e i) =
      nativeRaceMass E a (fun j ↦ concept (e j)) H α
        (fun j k ↦ priority (e j) (e (j.succAbove k))) i := by
  unfold indexedNativeMass nativeRaceMass
  rw [indexedRaceEvent_transport e]
  rfl

end
end MindFormal.A709HeldConcepts
