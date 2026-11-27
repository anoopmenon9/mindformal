import MindTag
import MindFormal.Run.A641Awareness.Directions
import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Chapters.Ch18.SameObject

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open Set
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
  (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
include hI

theorem focus_support (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hu : 0 ≤ u) (i : Fin N) (hqi : q i=0) :
    (∀ j,assembledInputs I.drift u q s j ≤
      assembledInputs I.drift u (Function.update q i 1) s j) ∧
    (∀ j,j ≠ i → assembledInputs I.drift u (Function.update q i 1) s j=
      assembledInputs I.drift u q s j) := by
  constructor
  · intro j
    by_cases hj : j=i
    · subst j
      apply transform_monotone
      simp only [rawInput,EquationInstance.drift,Function.update_self,hqi]
      linarith [hI.drive_attended (u i) (hu i) (mindValue s i)]
    · simp only [assembledInputs,rawInput,EquationInstance.drift,Function.update_of_ne hj]
      exact le_rfl
  · intro j hj
    simp only [assembledInputs,rawInput,EquationInstance.drift,Function.update_of_ne hj]

/-- MC1: an actual native off-to-on focus pulse, evaluated at its
matched complete state. The full signed input, transformed numerator,
whole pool and target floor remain in the weak own comparison. -/
@[clause "21.11" 19]
theorem result_21_11_19_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hu : 0 ≤ u) (i : Fin N) (hqi : q i=0) :
    assembledInputs I.drift u q s i/pool I.activity.σ (assembledInputs I.drift u q s) ≤
      assembledInputs I.drift u (Function.update q i 1) s i/
        pool I.activity.σ (assembledInputs I.drift u (Function.update q i 1) s) ∧
    normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i ≤
      normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u (Function.update q i 1) s) i := by
  have hf := focus_support I hI u q s hu i hqi
  have hn : ∀ j,0 ≤ assembledInputs I.drift u q s j := fun j ↦ I.transform.nonneg _
  have hn' : ∀ j,0 ≤ assembledInputs I.drift u (Function.update q i 1) s j :=
    fun j ↦ I.transform.nonneg _
  have hp : 0 < pool I.activity.σ (assembledInputs I.drift u q s) :=
    add_pos_of_pos_of_nonneg I.activity.σ_pos (Finset.sum_nonneg fun j _ ↦ hn j)
  have hp' : 0 < pool I.activity.σ (assembledInputs I.drift u (Function.update q i 1) s) :=
    add_pos_of_pos_of_nonneg I.activity.σ_pos (Finset.sum_nonneg fun j _ ↦ hn' j)
  refine ⟨?_,own_target_mono _ _ I.activity.σ_pos _ _ hn hn' i (hf.1 i) hf.2⟩
  have h := own_target_mono I.activity.σ 0 I.activity.σ_pos _ _ hn hn' i (hf.1 i) hf.2
  simpa only [normalizedTarget,sub_zero,max_eq_left (div_nonneg (hn i) hp.le),
    max_eq_left (div_nonneg (hn' i) hp'.le)] using h

/-- Every unchanged competitor pays the same increased entire pool,
including competitors on either side of the clipped target branch. -/
@[clause "21.11" 20]
theorem result_21_11_20_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hu : 0 ≤ u) (i j : Fin N) (hqi : q i=0) (hji : j ≠ i) :
    normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift u (Function.update q i 1) s) j ≤
      normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) j := by
  have hf := focus_support I hI u q s hu i hqi
  have hp : 0 < pool I.activity.σ (assembledInputs I.drift u q s) :=
    add_pos_of_pos_of_nonneg I.activity.σ_pos
      (Finset.sum_nonneg fun k _ ↦ I.transform.nonneg _)
  unfold normalizedTarget
  rw [hf.2 j hji]
  apply FourReads.other_support_antitone (I.transform.nonneg _) hp
  unfold pool
  exact add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ hf.1 k)

/-- The pulse changes drive at the same input and state. Thus gain,
primary delivery and every residual remain the original ones, and the
direct II difference contains only the nonnegative changed-drive term. -/
@[clause "21.11" 21]
theorem result_21_11_21_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hu : 0 ≤ u) (hs : PhysicalMindState s) (i j : Fin N) (hqi : q i=0) :
    assembledDrift I.drift u (Function.update q i 1) s (.inl (i,j))-
      assembledDrift I.drift u q s (.inl (i,j))=
      currentGain I.drift u s*(1-I.β)*I.presence (mindTrace s j)*
        (I.drive (u i) 1 (mindValue s i)-I.drive (u i) 0 (mindValue s i)) ∧
    0 ≤ assembledDrift I.drift u (Function.update q i 1) s (.inl (i,j))-
      assembledDrift I.drift u q s (.inl (i,j)) := by
  have he : assembledDrift I.drift u (Function.update q i 1) s (.inl (i,j))-
      assembledDrift I.drift u q s (.inl (i,j))=
      currentGain I.drift u s*(1-I.β)*I.presence (mindTrace s j)*
        (I.drive (u i) 1 (mindValue s i)-I.drive (u i) 0 (mindValue s i)) := by
    simp only [relation_drift_eq,structuralBracket,EquationInstance.drift,
      Function.update_self,hqi]
    ring
  refine ⟨he,?_⟩
  rw [he]
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (hI.gain_positive _ (fun a b ↦ abs_nonneg _)).le
    (sub_nonneg.mpr hI.binding_lt_one.le))
    (hI.presence_nonnegative _ (hs.2 j)))
    (sub_nonneg.mpr (hI.drive_attended (u i) (hu i) (mindValue s i)).le)

end
end MindFormal.A641Awareness
