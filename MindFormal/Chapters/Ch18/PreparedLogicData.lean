import MindFormal.Example.ReadWitnessRefinement
import MindFormal.Chapters.Ch18.ReadNoise
import MindFormal.Chapters.Ch10.Native
set_option linter.style.header false
set_option maxRecDepth 8192

namespace MindFormal.PreparedLogic
noncomputable section
open Set MeasureTheory ReadWitness
open scoped BigOperators NNReal

/-- The six words of UO1.7's represented positive-atomic battery. -/
def word : Fin 6 → List (Fin 4) := ![[],[0],[1],[2],[3],[0,2]]

def battery : Finset (List (Fin 4)) := Finset.univ.image word

/-- Two events, each with exactly two descriptions. -/
def partition : Setoid (Fin 4) where
  r i j := i.val / 2 = j.val / 2
  iseqv := ⟨fun _ ↦ rfl,fun h ↦ h.symm,fun h k ↦ h.trans k⟩

def covered (w : List (Fin 4)) (i : Fin 4) : Bool :=
  w.any (fun j ↦ decide (i.val / 2 = j.val / 2))

/-- The finite coverage computation is precisely the two-pair group relation for any word
and description. -/
theorem covered_iff (w : List (Fin 4)) (i : Fin 4) :
    covered w i = true ↔ Logic.groupRelation partition w i := by
  change covered w i = true ↔ ∃ j ∈ w, i.val / 2 = j.val / 2
  simp [covered]

def links (i j : Fin 4) : ℚ :=
  if i.val / 2 = j.val / 2 ∧ i ≠ j then 1/1000 else 0

def values : Fin 4 → Fin 2 → ℚ := 0

def input (w : List (Fin 4)) (i : Fin 4) : ℚ := if i ∈ w then 1 else 0

def load (w : List (Fin 4)) (i : Fin 4) : ℚ :=
  if i ∈ w then 1 else if covered w i then 3/10000 else 0

def coarse : Fin 4 → ℚ := fun _ ↦ 101/100000

def lo (w : List (Fin 4)) (k : ℕ) (i : Fin 4) : ℚ :=
  if k ≠ 0 ∧ i ∈ w then 4/25 else 0

def hi (w : List (Fin 4)) (_ : ℕ) (i : Fin 4) : ℚ :=
  if i ∈ w then 253/500 else 7/5000

def refined (w : List (Fin 4)) (k : ℕ) (i : Fin 4) : ℚ :=
  if i ∉ w ∧ covered w i = true then
    if k = 0 then 31/100000 else 11/50000
  else 3/500000

/-- All primitive signs are checked in the kernel. -/
theorem admitted : (data 1 (1/1000000) (1/100000) links values false).Admissible := by
  decide +kernel

/-- Every word presents a nonnegative primitive input at every description. -/
theorem input_nonneg (w : List (Fin 4)) (i : Fin 4) : 0 ≤ input w i := by
  unfold input; split <;> norm_num

/-- Every comparison load is nonnegative, including empty and inconsistent words. -/
theorem load_nonneg (w : List (Fin 4)) (i : Fin 4) : 0 ≤ load w i := by
  unfold load; split <;> (try split) <;> norm_num

/-- Every full relation and value writer, all modes and all returned inputs. -/
theorem writers_checked : ∀ b : Fin 6,
    DriftChecked 1 (1/1000000) (1/100000) links values false (input (word b)) := by
  decide +kernel

/-- Initial support bounds over the entire original box. -/
theorem coarse_checked : ∀ b : Fin 6,
    SupportChecked 1 (1/1000000) (1/100000) links values false
      (input (word b)) 0 1 (load (word b)) coarse := by
  decide +kernel

/-- The earlier comparison derives every proposed activity floor and cap. -/
theorem ranges_checked : ∀ b : Fin 6,
    RangeChecked 1 (1/1000000) (load (word b)) coarse (lo (word b)) (hi (word b)) := by
  unfold RangeChecked
  decide +kernel

/-- Support bounds on each derived rectangle, still for every focus mode
and every chronological history of the responsive world. -/
theorem refinement_checked : ∀ b : Fin 6, ∀ k : Fin 2,
    SupportChecked 1 (1/1000000) (1/100000) links values false
      (input (word b)) (lo (word b) k) (hi (word b) k)
      (load (word b)) (refined (word b) k) := by
  decide +kernel

/-- All six words and all four ports clear the same declared awareness bar.
These rational margins include the complete pool and the early-cell price. -/
theorem margins_checked : ∀ b : Fin 6, ∀ i : Fin 4,
    let T := targetQ 1 (1/1000000) (load (word b)) i
    let e₀ := errorQ 1 (load (word b)) (refined (word b) 0) i
    let e₁ := errorQ 1 (load (word b)) (refined (word b) 1) i
    0 ≤ T ∧ 0 ≤ e₀ ∧ 0 ≤ e₁ ∧
    (if covered (word b) i then
      (1/100000 : ℚ) < (19/20)*T - (e₀/20 + e₁ + 2/1000000000)
    else T + (e₀/20 + e₁ + 2/1000000000) < (1/100000 : ℚ)) := by
  decide +kernel

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)

/-- One mind, with only its word-presentation protocol changing. -/
def trial (w : List (Fin 4)) :=
  experiment admitted G hG (input w) (input_nonneg w)

def ownBox (b : Fin 6) := box admitted G hG (input (word b))
  (input_nonneg (word b)) (by norm_num) (writers_checked b)

def comparison (b : Fin 6) := ReadWitness.comparison admitted G hG (input (word b))
  (input_nonneg (word b)) (by norm_num) (writers_checked b)
  (load (word b)) coarse (load_nonneg (word b)) (coarse_checked b)

/-- The fixed read time and unit are chosen before any draw. -/
def deadline (w : List (Fin 4)) : Icc (0 : ℝ) ((trial G hG w).horizon : ℝ) :=
  ⟨10,by norm_num [trial,experiment]⟩

def unit : ℝ := 1

def atoms : Finset (Fin 4) := {0,2}

end
end MindFormal.PreparedLogic
