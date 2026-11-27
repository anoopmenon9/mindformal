import MindFormal.Example.PageReductions.MemoryWorld
set_option linter.style.header false

/-! A durable external bit and the same binary question as the internal
prepared memory. This is a constructor over the original world interface. -/
namespace MindFormal.PageReductions.Memory
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The world's durable mark adds its bit to each history-dependent return. -/
def storeMenu (bit : Bool) (k : Fin 2) : Fin 1 → ℝ :=
  fun _ ↦ 1 + (if bit then 1 else 0) + k.val

def storeWorld (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord) (bit : Bool) :
    ConstructedWorld (mind s hs) G :=
  { PageFamily.world (parameters s hs) G (storeMenu bit)
      (fun k _ ↦ by cases bit <;> dsimp [storeMenu] <;> positivity)
      select select_measurable with }

/-- The external arm has a common initial state. The differing bit lives
in the world's durable mark and is returned causally, without resetting the mind. -/
def storeExperiment (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) :
    StateExperiment Ω 1 2 Unit Unit Coord :=
  { experiment s hs G hG H false with world := storeWorld s hs G bit }

theorem store_same_start (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    (storeExperiment s hs G hG H false).start =
      (storeExperiment s hs G hG H true).start := rfl

theorem store_return (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord)
    (bit : Bool) (t : ℝ) (h : FiniteActionHistory (Fin 1)) (ω : Ω) :
    (storeWorld s hs G bit).world t h ω 0 =
      1 + (if bit then 1 else 0) + (nextIndex h % 2 : ℕ) := rfl

/-- The original native clocks remain active in the external arm too. -/
theorem store_native_release (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) (ω : Ω)
    (B : ℝ) (c : Bool) (k : ℕ) (hk : (k : ℝ) ≤ B) :
    ((((storeExperiment s hs G hG H bit).supportHistory ω).native B c).search k).event =
      some ((k : ℝ), 0) := by
  let R := (storeExperiment s hs G hG H bit).supportHistory ω
  let S := R.native B c
  have hrel : ∀ j : ℕ, (j : ℝ) ≤ B → S.release j = j ∧
      (S.search j).event = some ((j : ℝ), 0) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have he := (native_release_iff (S.search 0) (by simpa [S.initial_release] using hj) 0).mpr
        ⟨guards_qualify s hs (R.realPath (S.release 0)) c,
          fun i _ ↦ by have hi : i = 0 := Subsingleton.elim _ _; subst i; exact le_rfl,
          fun i _ _ ↦ Fin.zero_le i⟩
      exact ⟨by simpa using S.initial_release,
        by simpa only [S.initial_release, Nat.cast_zero] using he⟩
    | succ j ih =>
      intro hj
      have hj' : (j : ℝ) ≤ B := by push_cast at hj; linarith
      obtain ⟨_, he⟩ := ih hj'
      have hr : S.release (j+1) = ((j+1 : ℕ) : ℝ) := by
        rw [S.next_release j j 0 he]
        change (j : ℝ) + 1 = _
        simp
      have he' := (native_release_iff (S.search (j+1)) (hr ▸ hj) 0).mpr
        ⟨guards_qualify s hs (R.realPath (S.release (j+1))) c,
          fun i _ ↦ by have hi : i = 0 := Subsingleton.elim _ _; subst i; exact le_rfl,
          fun i _ _ ↦ Fin.zero_le i⟩
      exact ⟨hr, by simpa only [hr] using he'⟩
  exact (hrel k hk).2

end
end MindFormal.PageReductions.Memory
