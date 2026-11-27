import MindFormal.Example.PageReductions.PreparedBitContrast
import MindFormal.Equations.NativeCompletion
set_option linter.style.header false

/-! PAGE1 A6's original native action sequence, at every release and on every
finite horizon. Neither the world nor an external decoder reads the stored bit. -/
namespace MindFormal.PageReductions.NativeBit
noncomputable section
open Set MeasureTheory
open scoped NNReal

def preparedWinner (bit : Bool) : Fin 2 := if bit then 0 else 1

theorem prepared_guard (bit : Bool) (z : PhysicalState 2 2 Unit Unit)
    (hw : ∀ i, valueContrast z.val i =
      (if i = 0 then 1 else -1) * (if bit then 1 else -1)) :
    (mind preparedParameters).reads.guards false z (preparedWinner bit) = 1/2 ∧
      ∀ i, 0 ≤ (mind preparedParameters).reads.guards false z i → i = preparedWinner bit := by
  have hg (i : Fin 2) : (mind preparedParameters).reads.guards false z i =
      valueContrast z.val i - 1/2 := rfl
  simp only [hg, hw]
  cases bit <;> norm_num [preparedWinner]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complete original V sequence decodes A6 at the fixed half-unit
clearance. The same primitive family works for every finite H. -/
theorem prepared_native_release (G : EquationGround Ω (Coord 2))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) :
    ∀ᵐ ω ∂G.μ, ∀ k : ℕ, (k : ℝ) ≤ H →
      ((((preparedExperiment G hG H bit).supportHistory ω).native H false).search k).event =
        some ((k : ℝ), preparedWinner bit) := by
  filter_upwards [prepared_contrasts G hG H bit] with ω hw
  let R := (preparedExperiment G hG H bit).supportHistory ω
  let S := R.native H false
  have hrel : ∀ j : ℕ, (j : ℝ) ≤ H → S.release j = j ∧
      (S.search j).event = some ((j : ℝ), preparedWinner bit) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hguard := prepared_guard bit (R.realPath 0) (hw 0 ⟨le_rfl, H.property⟩)
      have he := (native_release_iff (S.search 0)
        (by simp [S.initial_release]) (preparedWinner bit)).mpr (by
          change 0 ≤ (mind preparedParameters).reads.guards false (R.realPath (S.release 0)) _ ∧ _
          rw [S.initial_release]
          refine ⟨by rw [hguard.1]; norm_num, ?_, ?_⟩
          · intro i hi
            have hh := hguard.2 i hi
            subst i
            exact le_rfl
          · intro i hi _
            exact (hguard.2 i hi).symm.le)
      exact ⟨by simpa using S.initial_release,
        by simpa only [S.initial_release, Nat.cast_zero] using he⟩
    | succ j ih =>
      intro hj
      have hj' : (j : ℝ) ≤ H := by push_cast at hj; linarith
      obtain ⟨_, he⟩ := ih hj'
      have hr : S.release (j+1) = ((j+1 : ℕ) : ℝ) := by
        rw [S.next_release j j (preparedWinner bit) he]
        change (j : ℝ) + 1 = _
        simp
      have hguard := prepared_guard bit (R.realPath (S.release (j+1)))
        (hw _ (by rw [hr]; exact ⟨Nat.cast_nonneg _, hj⟩))
      have he' := (native_release_iff (S.search (j+1)) (hr ▸ hj)
        (preparedWinner bit)).mpr (by
          refine ⟨by change 0 ≤ (mind preparedParameters).reads.guards false _ _
                     rw [hguard.1]; norm_num, ?_, ?_⟩
          · intro i hi
            have hh := hguard.2 i hi
            subst i
            exact le_rfl
          · intro i hi _
            exact (hguard.2 i hi).symm.le)
      exact ⟨hr, by simpa only [hr] using he'⟩
  exact fun k hk ↦ (hrel k hk).2

end
end MindFormal.PageReductions.NativeBit
