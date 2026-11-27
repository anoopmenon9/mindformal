import MindFormal.Run.A630TwoRaces.Coefficients
import MindFormal.Run.A640ImaginedGoal.Family
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set GroupsWorld
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]

theorem native_focus_fractions {I : EquationInstance N n T Λ J}
    (A : DeterministicAdmission I) (u : Fin N → ℝ) (hu : 0 ≤ u)
    (s : MindState (Fin N) n T Λ) (i : Fin N) :
    let K := assembledInputs I.drift u 0 s
    let q : Fin N → ℝ := fun j ↦ if j = i then 1 else 0
    let d := assembledInputs I.drift u q s i - K i
    0 ≤ d ∧ assembledInputs I.drift u q s = Function.update K i (K i + d) ∧
      pool I.activity.σ (assembledInputs I.drift u q s) = pool I.activity.σ K + d ∧
      (0 ≤ normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i -
        normalizedTarget I.activity.σ I.activity.g K i ∧
        normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i -
          normalizedTarget I.activity.σ I.activity.g K i ≤
            d * (pool I.activity.σ K - K i) / (pool I.activity.σ K * (pool I.activity.σ K + d))) ∧
      (∀ j, j ≠ i →
        -K j * d / (pool I.activity.σ K * (pool I.activity.σ K + d)) ≤
          normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) j -
            normalizedTarget I.activity.σ I.activity.g K j ∧
        normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) j -
          normalizedTarget I.activity.σ I.activity.g K j ≤ 0) := by
  dsimp only
  set K := assembledInputs I.drift u 0 s
  set q : Fin N → ℝ := fun j ↦ if j = i then 1 else 0
  set d := assembledInputs I.drift u q s i - K i
  have hd : 0 ≤ d := by
    apply sub_nonneg.mpr
    apply A640ImaginedGoal.transform_monotone
    dsimp [assembledInputs, rawInput, K, q]
    simp only [ite_true]
    have hh := A.drive_attended (u i) (hu i) (mindValue s i)
    change I.drive (u i) 0 (mindValue s i) + _ + _ ≤ I.drive (u i) 1 (mindValue s i) + _ + _
    linarith
  have he : assembledInputs I.drift u q s = Function.update K i (K i + d) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [d]
    · simp [assembledInputs, rawInput, q, K, hj]
  refine ⟨hd, he, ?_⟩
  rw [he]
  exact fixed_state_focus I.activity.σ_pos K (fun _ ↦ I.transform.nonneg _) i hd

end
end MindFormal.A630TwoRaces
