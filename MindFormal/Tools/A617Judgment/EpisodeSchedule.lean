import MindFormal.Tools.A617Judgment.EpisodeSimpleTimes
import MindFormal.Tools.A617Judgment.EpisodeJumpList
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
set_option linter.style.header false

/-! The explicit clock atoms determine a finite ordered episode schedule.
The same initial world is carried through each arrival. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open LevyStochCalc.Poisson
open scoped Topology
variable {I : Type*}

abbrev AtomIndex := ℕ ×ₗ ℕ
abbrev TimedIndex := ℝ ×ₗ AtomIndex

def key (ω : Space (I → I)) (n j : ℕ) : TimedIndex :=
  toLex ((point ω n j).1, toLex (n,j))

def keys (ω : Space (I → I)) (K : ℕ) : Finset TimedIndex :=
  (range K).biUnion fun n ↦ (range (ω n).1.down).image (key ω n)

def keyPoint (ω : Space (I → I)) (z : TimedIndex) : ℝ × (I → I) :=
  point ω (ofLex (ofLex z).2).1 (ofLex (ofLex z).2).2

theorem keys_time (ω : Space (I → I)) (K : ℕ) {z : TimedIndex} (hz : z ∈ keys ω K) :
    (ofLex z).1 = (keyPoint ω z).1 := by
  obtain ⟨n,_,hz⟩ := Finset.mem_biUnion.1 hz
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.1 hz
  rfl

def schedule (ω : Space (I → I)) (K : ℕ) : List (FiniteJumps.Event I) :=
  ((keys ω K).sort).map fun z ↦ ((ofLex z).1,(keyPoint ω z).2)

theorem keys_lt_time (ω : Space (I → I)) (hω : Simple ω) (K : ℕ)
    {z w : TimedIndex} (hz : z ∈ keys ω K) (hw : w ∈ keys ω K) (hzw : z < w) :
    (ofLex z).1 < (ofLex w).1 := by
  have hle := Prod.Lex.monotone_fst z w hzw.le
  apply lt_of_le_of_ne hle
  intro he
  have hid : ofLex (ofLex z).2 = ofLex (ofLex w).2 := by
    apply hω.2.2
    change (keyPoint ω z).1 = (keyPoint ω w).1
    rw [← keys_time ω K hz,← keys_time ω K hw]
    exact he
  have hid' : (ofLex z).2 = (ofLex w).2 := congrArg toLex hid
  exact hzw.ne (congrArg toLex (Prod.ext he hid'))

theorem schedule_strict (ω : Space (I → I)) (hω : Simple ω) (K : ℕ) :
    (schedule ω K).Pairwise (fun e f ↦ e.1 < f.1) := by
  apply List.pairwise_map.2
  apply ((keys ω K).sortedLT_sort.pairwise).imp_of_mem
  intro z w hz hw hzw
  exact keys_lt_time ω hω K ((Finset.mem_sort (· ≤ ·)).1 hz) ((Finset.mem_sort (· ≤ ·)).1 hw) hzw

theorem schedule_positive (ω : Space (I → I)) (hω : Simple ω) (K : ℕ) :
    ∀ e ∈ schedule ω K, 0 < e.1 := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.1 he
  change 0 < (ofLex z).1
  rw [keys_time ω K ((Finset.mem_sort (· ≤ ·)).1 hz)]
  exact hω.2.1 _ _

def world (ω : Space (I → I)) (K : ℕ) (initial : I) : ℝ → I :=
  FiniteJumps.through initial (schedule ω K)

theorem world_initial (ω : Space (I → I)) (hω : Simple ω) (K : ℕ) (initial : I) :
    world ω K initial 0 = initial :=
  FiniteJumps.through_zero initial _ (schedule_positive ω hω K)

theorem world_cadlag [TopologicalSpace I] (ω : Space (I → I)) (K : ℕ) (initial : I) :
    IsCadlag (world ω K initial) := FiniteJumps.through_cadlag _ _

theorem world_measurable [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (ω : Space (I → I)) (K : ℕ) (initial : I) :
    Measurable (world ω K initial) := FiniteJumps.measurable_through _ _

end
end MindFormal.A617Judgment.Episodes.Clock
