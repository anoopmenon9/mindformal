import MindFormal.Example.PageReductions.LoadedBitSolution
import MindFormal.Equations.NativeComparison
import MindFormal.Run.NativeHeldFocus
set_option linter.style.header false

/-! PAGE1 A7's sensory-loaded bit is read by the original V record on every
late two-unit observation window. The starts and primitive family are common. -/
namespace MindFormal.PageReductions.NativeBit
noncomputable section
open Set MeasureTheory
open scoped NNReal

def loadedCrossing : ℝ := Real.log (5/4)

theorem loadedCrossing_bounds : 0 < loadedCrossing ∧ loadedCrossing < 1 := by
  constructor
  · exact Real.log_pos (by norm_num)
  · have hh := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
      (by norm_num : (5/4:ℝ) ≠ 1)
    change Real.log (5/4) < 1
    linarith

theorem loadedCrossing_exp : Real.exp (-loadedCrossing) = 4/5 := by
  rw [Real.exp_neg, loadedCrossing, Real.exp_log (by norm_num : (0:ℝ) < 5/4)]
  norm_num

theorem loaded_guard (z : PhysicalState 1 2 Unit Unit) (i : Fin 1) :
    loadedMind.reads.guards false z i = loadedContrast z.val := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change loadedContrast z.val - 0 = _
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The loaded bit has exactly the source's crossing time and signs. -/
theorem loaded_signs (G : EquationGround Ω (Coord 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (bit : Bool) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0:ℝ) H,
      (loadedContrast (((loadedExperiment G hG H bit).supportHistory ω).state t) < 0 ↔
        bit = false ∨ t < loadedCrossing) ∧
      (0 ≤ loadedContrast (((loadedExperiment G hG H bit).supportHistory ω).state t) ↔
        bit = true ∧ loadedCrossing ≤ t) := by
  filter_upwards [loaded_formulas G hG H bit] with ω hf t ht
  let w := fun s ↦ loadedContrast (((loadedExperiment G hG H bit).supportHistory ω).state s)
  have hτ := loadedCrossing_bounds
  have hfirst (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hsH : s ≤ H) :
      w s < 0 ↔ bit = false ∨ s < loadedCrossing := by
    rw [show w s = (if bit then 4 else 0)-
      (1+(if bit then 4 else 0))*Real.exp (-s) from hf.1 s hs hsH]
    cases bit with
    | false => simp [Real.exp_pos]
    | true =>
      simp only [↓reduceIte, Bool.true_eq_false, false_or]
      have hn : s < loadedCrossing ↔ 4/5 < Real.exp (-s) := by
        rw [← loadedCrossing_exp, Real.exp_lt_exp]
        constructor <;> intro h <;> linarith
      constructor <;> intro h
      · exact hn.mpr (by linarith)
      · have := hn.mp h; linarith
  have hneg : w t < 0 ↔ bit = false ∨ t < loadedCrossing := by
    by_cases ht1 : t ≤ 1
    · exact hfirst t ⟨ht.1, ht1⟩ ht.2
    · have hh := hf.2 t (le_of_not_ge ht1) ht.2
      change w t = w 1 * _ at hh
      rw [hh, mul_neg_iff]
      simp only [not_lt.mpr (Real.exp_pos _).le, and_false, false_or, Real.exp_pos, and_true]
      rw [
        hfirst 1 (by norm_num) ((le_of_not_ge ht1).trans ht.2)]
      simp only [not_lt.mpr hτ.2.le, or_false,
        not_lt.mpr (hτ.2.le.trans (le_of_not_ge ht1)), or_false]
  refine ⟨hneg, ?_⟩
  rw [← not_lt, hneg]
  cases bit <;> simp

/-- A7's full original native schedule: no acts for zero, and the exact
crossing followed by every unit release for one. -/
theorem loaded_native (G : EquationGround Ω (Coord 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) :
    (∀ᵐ ω ∂G.μ, ∀ k,
      ((((loadedExperiment G hG H false).supportHistory ω).native H false).search k).event =
        none) ∧
    (∀ᵐ ω ∂G.μ, ∀ k : ℕ, loadedCrossing+k ≤ H →
      ((((loadedExperiment G hG H true).supportHistory ω).native H false).search k).event =
        some (loadedCrossing+k, 0)) := by
  constructor
  · filter_upwards [loaded_signs G hG H false] with ω hs
    let R := (loadedExperiment G hG H false).supportHistory ω
    exact native_schedule_quiet (R.native H false) (by
      intro t ht _ i
      change loadedMind.reads.guards false (R.realPath t) i < 0
      rw [loaded_guard]
      exact (hs t ht).1.mpr (Or.inl rfl))
  · filter_upwards [loaded_signs G hG H true] with ω hs
    let R := (loadedExperiment G hG H true).supportHistory ω
    let S := R.native H false
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [Nat.cast_zero, add_zero] at hk ⊢
      apply (native_event_iff (S.search 0) 0).mpr
      refine ⟨by rw [S.initial_release]; exact loadedCrossing_bounds.1.le, hk, ?_, ?_, ?_, ?_⟩
      · change 0 ≤ loadedMind.reads.guards false (R.realPath loadedCrossing) 0
        rw [loaded_guard]
        exact (hs _ ⟨loadedCrossing_bounds.1.le, hk⟩).2.mpr ⟨rfl, le_rfl⟩
      · intro t ht hlt i
        rw [S.initial_release] at ht
        change loadedMind.reads.guards false (R.realPath t) i < 0
        rw [loaded_guard]
        exact (hs _ ⟨ht, hlt.le.trans hk⟩).1.mpr (Or.inr hlt)
      · intro i _
        exact le_of_eq (congrArg _ (Subsingleton.elim i 0))
      · intro i _ _
        exact Fin.zero_le i
    | succ k ih =>
      intro hk
      have hk' : loadedCrossing+k ≤ H := by push_cast at hk; linarith
      have hr : S.release (k+1) = loadedCrossing+(k+1:ℕ) := by
        rw [S.next_release k _ _ (ih hk')]
        change loadedCrossing+(k:ℝ)+1 = _
        push_cast
        ring
      have he := (native_release_iff (S.search (k+1)) (hr ▸ hk) 0).mpr (by
        refine ⟨?_, ?_, ?_⟩
        · change 0 ≤ loadedMind.reads.guards false (R.realPath (S.release (k+1))) 0
          rw [loaded_guard, hr]
          exact (hs _ ⟨by positivity [loadedCrossing_bounds.1], hk⟩).2.mpr
            ⟨rfl, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩
        · intro i _
          exact le_of_eq (congrArg _ (Subsingleton.elim i 0))
        · intro i _ _
          exact Fin.zero_le i)
      simpa only [hr] using he

/-- Every observation window [T,T+2], T≥1, separates the two complete
native action records with zero error. -/
theorem loaded_late_read (G : EquationGround Ω (Coord 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) {T : ℝ} (hT : 1 ≤ T) (hTH : T + 2 ≤ H) :
    (∀ᵐ ω ∂G.μ, ∀ k,
      ((((loadedExperiment G hG H false).supportHistory ω).native H false).search k).event =
        none) ∧
    (∀ᵐ ω ∂G.μ, ∃ k : ℕ, ∃ t ∈ Ioo T (T+2),
      ((((loadedExperiment G hG H true).supportHistory ω).native H false).search k).event =
        some (t, 0)) := by
  refine ⟨(loaded_native G hG H).1, ?_⟩
  filter_upwards [(loaded_native G hG H).2] with ω hn
  let k := Nat.floor T + 1
  have hf := Nat.floor_le (by linarith : (0:ℝ) ≤ T)
  have hg := Nat.lt_floor_add_one T
  have ht : loadedCrossing+(k:ℝ) ∈ Ioo T (T+2) := by
    dsimp [k]
    push_cast
    constructor <;> linarith [loadedCrossing_bounds.1, loadedCrossing_bounds.2]
  exact ⟨k, loadedCrossing+k, ht, hn k (ht.2.le.trans hTH)⟩

end
end MindFormal.PageReductions.NativeBit
