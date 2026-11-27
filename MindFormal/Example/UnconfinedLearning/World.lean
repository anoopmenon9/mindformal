import MindFormal.Example.UnconfinedLearning.Admission
import MindFormal.Example.PageRun
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.ActMemorySplice
import MindFormal.Run.Ground
set_option linter.style.header false

/-! ST7's singleton bounded homogeneous bit world. All records enter
through strict past; no solution or external time schedule is supplied. -/
namespace MindFormal.UnconfinedLearning
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Each received act toggles the entering bit. Elapsed time and noise
do not enter this deterministic homogeneous memory rule. -/
def bitAdvance (m : Bool) (_t _z : ℝ) (acts : List ℝ) : Bool :=
  m ^^ decide (acts.length % 2 = 1)

theorem parity_add (n k : ℕ) : decide ((n+k)%2=1) =
    (decide (n%2=1) ^^ decide (k%2=1)) := by
  by_cases hn : n%2=1 <;> by_cases hk : k%2=1 <;>
    simp [hn, hk] <;> omega

def bitRule : HomogeneousActRule Bool where
  advance := bitAdvance
  zero := by intro m; simp [bitAdvance]
  compose := by
    intro m c t z w past future
    simp only [bitAdvance, List.length_append, List.length_map, parity_add, Bool.xor_assoc]

/-- Input emitted by the initially zero bit after the received record. -/
def bitRead (h : FiniteActionHistory (Fin 1)) : ℝ :=
  if nextIndex h % 2 = 0 then 1 else 2

theorem bitRead_batch (h : FiniteActionHistory (Fin 1)) :
    bitRead h = if bitRule.advance false 0 0 (historyTimes h) then 2 else 1 := by
  have hp : nextIndex h % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases hn : nextIndex h % 2 = 0
  · simp [bitRead, bitRule, bitAdvance, historyTimes, hn]
  · have ho : nextIndex h % 2 = 1 := by omega
    simp [bitRead, bitRule, bitAdvance, historyTimes, ho]

theorem bitRead_measurable : Measurable bitRead := by
  unfold bitRead
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_eq_fun
    ((measurable_of_countable (fun n : ℕ ↦ n%2)).comp nextIndex_measurable) measurable_const

theorem bitRead_bounds (h : FiniteActionHistory (Fin 1)) :
    bitRead h = 1 ∨ bitRead h = 2 := by
  unfold bitRead
  split_ifs <;> simp

theorem bitRead_empty : bitRead (emptyHistory (Fin 1)) = 1 := by
  have hn : nextIndex (emptyHistory (Fin 1)) = 0 := (Nat.find_eq_zero _).mpr rfl
  simp [bitRead, hn]

theorem bitRead_single (s : ℝ) :
    bitRead (recordAction (emptyHistory (Fin 1)) 0 s 0) = 2 := by
  let : DecidableEq (Fin 1) := fun a b ↦ Classical.propDecidable (a=b)
  have hn : nextIndex (recordAction (emptyHistory (Fin 1)) 0 s 0) = 1 := by
    apply (Nat.find_eq_iff _).mpr
    constructor
    · simp [recordAction, emptyHistory, emptyActionSlot]
    · intro k hk
      have : k=0 := by omega
      subst k
      simp [recordAction]
  simp [bitRead, hn]

/-- Every next received actual act reverses the input level. Its time
enters only when the strict-past restriction admits that record. -/
theorem bitRead_toggle (h : FiniteActionHistory (Fin 1)) (hh : ChronologicalHistory h)
    (s : ℝ) : bitRead (recordAction h (nextIndex h) s 0) = 3-bitRead h := by
  let : DecidableEq (Fin 1) := fun a b ↦ Classical.propDecidable (a=b)
  have hn : nextIndex (recordAction h (nextIndex h) s 0) = nextIndex h+1 := by
    apply (Nat.find_eq_iff _).mpr
    constructor
    · simp only [recordAction, Function.update_of_ne (by omega : nextIndex h+1 ≠ nextIndex h)]
      rw [chronological_after_next hh (Nat.le_succ _)]
      rfl
    · intro k hk
      by_cases he : k=nextIndex h
      · subst k; simp [recordAction]
      · simpa only [recordAction, Function.update_of_ne he] using
          nextIndex_minimal h (by omega : k < nextIndex h)
  unfold bitRead
  rw [hn]
  have hm := Nat.mod_lt (nextIndex h) (by norm_num : 0 < 2)
  split_ifs <;> norm_num at * <;> omega

/-- A simultaneous act is absent from its own input; it enters strictly later. -/
theorem bitRead_at_and_after_zero :
    bitRead (actionPast 0 (recordAction (emptyHistory (Fin 1)) 0 0 0)) = 1 ∧
    ∀ t : ℝ, 0 < t →
      bitRead (actionPast t (recordAction (emptyHistory (Fin 1)) 0 0 0)) = 2 := by
  constructor
  · rw [actionPast_recordAction _ 0 0 0 0 rfl le_rfl]
    have he : actionPast 0 (emptyHistory (Fin 1)) = emptyHistory (Fin 1) := by
      apply Subtype.ext
      funext k
      simp [actionPast, emptyHistory, emptyActionSlot]
    rw [he, bitRead_empty]
  · intro t ht
    have he : actionPast t (recordAction (emptyHistory (Fin 1)) 0 0 0) =
        recordAction (emptyHistory (Fin 1)) 0 0 0 := by
      apply Subtype.ext
      funext k
      by_cases hk : k=0
      · subst k; simp [actionPast, recordAction, ht]
      · simp [actionPast, recordAction, hk, emptyHistory, emptyActionSlot]
    rw [he, bitRead_single]

theorem bitRead_at_zero (h : FiniteActionHistory (Fin 1)) (hh : ChronologicalHistory h) :
    bitRead (actionPast 0 h) = 1 := by
  have he : actionPast 0 h = emptyHistory (Fin 1) := by
    apply Subtype.ext
    funext k
    cases hk : (h.val k).2 with
    | inl i =>
      simp [actionPast, not_lt.mpr (hh.1 k i hk), emptyHistory]
    | inr u =>
      have hc := hh.2.2.2 k (by cases u; exact hk)
      simp [actionPast, hc, emptyHistory, emptyActionSlot]
  rw [he, bitRead_empty]

theorem strictBit_measurable :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 1) ↦ bitRead (actionPast p.1 p.2)) :=
  bitRead_measurable.comp actionPast_measurable

theorem strictBit_vector_measurable :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 1) ↦
      fun _ : Fin 1 ↦ bitRead (actionPast p.1 p.2)) :=
  (continuous_pi (fun _ : Fin 1 ↦ continuous_id)).measurable.comp strictBit_measurable

def bitWorld {Ω : Type*} : ℝ → FiniteActionHistory (Fin 1) → Ω → Fin 1 → ℝ :=
  fun _ h _ _ ↦ bitRead h

def bitMenu (k : Fin 2) : Fin 1 → ℝ := fun _ ↦ if k=0 then 1 else 2

def bitSelect (_t : ℝ) (h : FiniteActionHistory (Fin 1)) : Fin 2 :=
  if nextIndex h % 2 = 0 then 0 else 1

theorem bitSelect_measurable : Measurable (Function.uncurry bitSelect) := by
  unfold bitSelect Function.uncurry
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_eq_fun
    ((measurable_of_countable (fun n : ℕ ↦ n%2)).comp
      (nextIndex_measurable.comp measurable_snd)) measurable_const

theorem bitMenu_nonnegative (k : Fin 2) : 0 ≤ bitMenu k := by
  intro i
  dsimp [bitMenu]
  split_ifs <;> norm_num at *

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The exact bounded, own-action-responsive singleton source world. -/
def world (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord) :
    ConstructedWorld (mind ε) G :=
  let W := PageFamily.world (primitiveParameters ε hε) G bitMenu
    bitMenu_nonnegative bitSelect bitSelect_measurable
  { world := W.world
    causal := W.causal
    nonnegative := W.nonnegative
    off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i)) }

theorem world_eq (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord) :
    (world ε hε G).world = bitWorld := by
  funext t h ω i
  dsimp [world, PageFamily.world, PageFamily.inputRead, bitSelect, bitMenu, bitWorld, bitRead]
  split_ifs <;> norm_num at *

end
end MindFormal.UnconfinedLearning
