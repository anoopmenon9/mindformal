import Mathlib

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory ProbabilityTheory

/-- The deterministic nonnegative-integer drift has no invariant
probability. No moment or integrability premise is needed. -/
theorem nat_shift_no_invariant (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    μ.map Nat.succ ≠ μ := by
  intro hi
  have hm : Measurable Nat.succ := measurable_of_countable _
  have masses : ∀ n, μ {n} = 0 := by
    intro n
    induction n with
    | zero =>
      have he := congrArg (fun ν : Measure ℕ ↦ ν {0}) hi
      have hp : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext x; simp
      rw [Measure.map_apply hm (measurableSet_singleton 0), hp, measure_empty] at he
      exact he.symm
    | succ n ih =>
      have he := congrArg (fun ν : Measure ℕ ↦ ν {Nat.succ n}) hi
      have hp : Nat.succ ⁻¹' ({Nat.succ n} : Set ℕ) = {n} := by ext x; simp
      rw [Measure.map_apply hm (measurableSet_singleton (Nat.succ n)), hp, ih] at he
      exact he.symm
  have hz : μ = 0 := Measure.ext_of_singleton (fun n ↦ by simpa using masses n)
  have hu : μ univ = 1 := measure_univ
  rw [hz] at hu
  simp at hu

/-- Any complete-state kernel whose declared world marginal advances
deterministically has no invariant joint probability. Other coordinates
may have arbitrary dynamics and arbitrary dependence on that world. -/
theorem drifting_kernel_no_invariant {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) (read : X → ℕ) (hread : Measurable read)
    (drift : ∀ x, (κ x).map read = Measure.dirac (Nat.succ (read x))) :
    ¬ ∃ π : Measure X, IsProbabilityMeasure π ∧ κ ∘ₘ π = π := by
  rintro ⟨π, hp, hi⟩
  let : IsProbabilityMeasure π := hp
  have hs : Measurable Nat.succ := measurable_of_countable _
  have hk : κ.map read = Kernel.deterministic (Nat.succ ∘ read) (hs.comp hread) := by
    apply Kernel.ext
    intro x
    rw [Kernel.map_apply _ hread, Kernel.deterministic_apply]
    exact drift x
  have he := congrArg (fun μ : Measure X ↦ μ.map read) hi
  rw [Measure.map_comp _ _ hread, hk, Measure.deterministic_comp_eq_map] at he
  have he' : (π.map read).map Nat.succ = π.map read := by
    rw [Measure.map_map hs hread]
    exact he
  exact nat_shift_no_invariant (π.map read) he'

/-- Even without an assumed homogeneous kernel, a measurable joint
process with this world update cannot have equal consecutive laws. -/
theorem drifting_records_different {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (now next : Ω → X) (hn : Measurable now) (ht : Measurable next)
    (read : X → ℕ) (hr : Measurable read)
    (advance : ∀ ω, read (next ω) = Nat.succ (read (now ω))) :
    ρ.map now ≠ ρ.map next := by
  intro he
  have hp := congrArg (fun μ : Measure X ↦ μ.map read) he
  rw [Measure.map_map hr hn, Measure.map_map hr ht] at hp
  have heq : read ∘ next = Nat.succ ∘ (read ∘ now) := funext advance
  rw [heq] at hp
  have hs : Measurable Nat.succ := measurable_of_countable _
  exact nat_shift_no_invariant (ρ.map (read ∘ now))
    ((Measure.map_map hs (hr.comp hn)).trans hp.symm)

end
end MindFormal.CompanionSocial
