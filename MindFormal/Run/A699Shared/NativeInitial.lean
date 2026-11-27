import MindFormal.Run.A699Shared.NativeRace
import MindFormal.Tools.A699Shared.PassageAtoms
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Specified entering activities inherit nonnegativity from the physical
native state; this is not an extra assumption on the race data. -/
theorem native_start_nonnegative {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    (start : Fin (m + 1) → ℝ)
    (hstart : ∀ᵐ ω ∂μ, ∀ j, activity E.observed a 0 ω (concept j) = start j) :
    ∀ j, 0 ≤ start j := by
  obtain ⟨ω, hp, hs⟩ := (E.observed.physical.and hstart).exists
  intro j
  rw [← hs j]
  exact (hp a 0).1 (concept j)

/-- The initial atom of each actual concept time is entering awareness,
without any restriction on the native loading or later continuation. -/
theorem native_initial_atoms {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    (H : ℝ≥0) (α : ℝ) (start : Fin (m + 1) → ℝ)
    (hstart : ∀ᵐ ω ∂μ, ∀ j, activity E.observed a 0 ω (concept j) = start j) :
    ∀ᵐ ω ∂μ, ∀ j, nativeConceptTimes E a concept H α j ω = 0 ↔ α ≤ start j := by
  filter_upwards [hstart] with ω hs j
  rw [nativeConceptTimes, compactFirstHit_zero_iff]
  change (α ≤ activity E.observed a (0 : ℝ).toNNReal ω (concept j)) ↔ _
  rw [Real.toNNReal_zero, hs j]

/-- Exact native probabilities when some concept starts aware or the
deadline is zero. For priority reads this selects the earliest initially
aware label; for the all-weak read every initially aware label has mass one.
The zero-awareness case follows since all native entering activities are
nonnegative. No noise independence, subthreshold start or positive horizon
is needed. -/
theorem native_initial_race {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    (H : ℝ≥0) (α : ℝ) (start : Fin (m + 1) → ℝ)
    (hstart : ∀ᵐ ω ∂μ, ∀ j, activity E.observed a 0 ω (concept j) = start j)
    (hzero : (∃ k, α ≤ start k) ∨ H = 0) (i : Fin (m + 1)) (strict : Fin m → Bool) :
    μ.real (raceEvent (nativeConceptTimes E a concept H α)
      (nativeConceptTimes E a concept H α) i H strict) =
      if α ≤ start i ∧ ∀ j, strict j = true → start (i.succAbove j) < α then 1 else 0 := by
  apply probability_of_ae_iff
  filter_upwards [native_initial_atoms E a concept H α start hstart] with ω ha
  have hz : (∃ k, nativeConceptTimes E a concept H α k ω = 0) ∨ (H : ℝ≥0∞) = 0 := by
    rcases hzero with ⟨k, hk⟩ | hH
    · exact Or.inl ⟨k, (ha k).mpr hk⟩
    · exact Or.inr (by simp only [hH, ENNReal.coe_zero])
  have hh := race_initial_iff (fun j ↦ nativeConceptTimes E a concept H α j ω)
    i H strict hz
  simpa only [raceEvent, mem_ofPred_eq, ne_eq, ha, not_le] using hh

end
end MindFormal.A699Shared
