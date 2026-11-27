import MindFormal.Chapters.Ch07Concepts.ConceptAlgebra
set_option linter.style.header false

/-! The literal/conjunction repertoire in 10.22; no parity concept is
excluded from the equations. These predicates describe only this repertoire. -/
namespace MindFormal.Concepts
open Finset

abbrev BinaryDisplay := Fin 3 → Bool

def cueMatches (known : Finset (Fin 3)) (cue display : BinaryDisplay) : Prop :=
  ∀ j ∈ known, display j = cue j

instance (known : Finset (Fin 3)) (cue display : BinaryDisplay) :
    Decidable (cueMatches known cue display) := inferInstanceAs
      (Decidable (∀ j ∈ known, display j = cue j))

def parityAnswer (display : BinaryDisplay) : Bool :=
  (display 0 ^^ display 1) ^^ display 2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
-- Kernel evaluation enumerates all literals and eight displays.
theorem literal_covers_four :
    ∀ (j : Fin 3) (cue : BinaryDisplay),
      (univ.filter (cueMatches {j} cue)).card = 4 ∧
      ∀ display, cueMatches {j} cue display → display j = cue j := by
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
-- Kernel evaluation checks every feature subset and pair of eight displays.
theorem parity_pure_iff_complete :
    ∀ (known : Finset (Fin 3)) (cue : BinaryDisplay),
      (∀ x y, cueMatches known cue x → cueMatches known cue y →
        parityAnswer x = parityAnswer y) ↔ known = univ := by
  decide

set_option maxRecDepth 4000 in
theorem complete_cue_covers_one :
    ∀ (cue : BinaryDisplay), (univ.filter (cueMatches univ cue)).card = 1 := by
  decide

/-- IL5.2's one-encounter comparison: expectations of the finite error
indicators add without an independence assumption on those indicators. -/
theorem encounter_error_sums (K : ℕ) :
    (∑ t ∈ range K, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) = 1 - (1 / 2 : ℝ) ^ K ∧
    (∑ t ∈ range K, (1 / 2 : ℝ) * (7 / 8 : ℝ) ^ t) =
      4 * (1 - (7 / 8 : ℝ) ^ K) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ, ih.1, ih.2, pow_succ, pow_succ]
    constructor <;> ring

theorem fresh_criterion_gap : 0 < 3 - 4 * (7 / 8 : ℝ) ^ 32 := by norm_num

end MindFormal.Concepts
