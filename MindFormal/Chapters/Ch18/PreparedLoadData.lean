import MindFormal.Example.ReadWitnessOutput
import MindFormal.Chapters.Ch18.ReadNoise
set_option linter.style.header false
set_option maxRecDepth 8192

namespace MindFormal.PreparedLoad
noncomputable section
open Set MeasureTheory ReadWitness
open scoped BigOperators NNReal

/-- RM1.18's five predeclared complete pools. Only a third world's input
changes; the admitted mind, compared inputs and prepared values are fixed. -/
def pools : Fin 5 → ℚ := ![3,31/10,18/5,9/2,11/2]
def links : Fin 4 → Fin 4 → ℚ := 0
def values (i : Fin 4) (b : Fin 2) : ℚ := if i = 1 ∧ b = 0 then 1/10 else 0
def input (a : Fin 5) : Fin 4 → ℚ := ![8/5,1,pools a - 27/10,0]
def coarse : Fin 4 → ℚ := fun _ ↦ 1/100000

def need (i : Fin 4) : ℚ := 1/5 - values i 0

def annotation (i : Fin 4) : Bool := i == 1

def frequency : Fin 2 → ℚ := ![13/20,7/20]

def unit : ℝ := 2 * (1 - Real.exp (-3)) / 3

def tolerance : ℝ := 1/100

def error : ℝ := 1/10000

def winner (a : Fin 5) : Fin 4 := if a.val < 3 then 1 else 0

def attentionPort (a : Fin 5) : Fin 4 := if a = 4 then 2 else 0

/-- Admission checks every coefficient and every positive nontrace loading. -/
theorem admitted : (data (1/10) (1/10) (1/5) links values true).Admissible := by
  decide +kernel

/-- All five declared presentations are nonnegative in every coordinate. -/
theorem input_nonneg : ∀ a i, 0 ≤ input a i := by decide +kernel

/-- Every full relation/value writer obeys the rational cap at all five pools, uniformly
over the coefficient box. -/
theorem writers_checked : ∀ a,
    DriftChecked (1/10) (1/10) (1/5) links values true (input a) := by decide +kernel

/-- The complete support computation fits the declared error at every pool, over all focus
modes and returned inputs. -/
theorem supports_checked : ∀ a,
    SupportChecked (1/10) (1/10) (1/5) links values true (input a) 0 1 (input a) coarse := by
  decide +kernel

/-- The computed complete-pool bill is below 0.0001, including the
value bank's excursion. This is stronger than the order's 0.001 budget. -/
theorem error_checked : ∀ a i,
    0 ≤ errorQ (1/10) (input a) coarse i ∧
    errorQ (1/10) (input a) coarse i + 2/1000000000 + 1/1000000 ≤ (1/10000 : ℚ) := by
  decide +kernel

/-- All requested majority signs are strict, including every intermediate
load. Port 2 loses its valid conclusion first; port 1 loses its false one last. -/
theorem awareness_checked : ∀ a : Fin 5, ∀ i : Fin 2,
    let j : Fin 4 := Fin.castLE (by omega) i
    let T := targetQ (1/10) (1/10) (input a) j
    if (if j = 0 then a.val < 4 else a.val < 2) then
      (1/5 : ℚ) + 1/10000 < (19/20)*T
    else T + 1/10000 < (1/5 : ℚ) := by
  decide +kernel

/-- Every load has an aware candidate by the deadline, including the
additional competing content when the compared pair is no longer aware. -/
theorem attention_checked : ∀ a,
    (1/5 : ℚ) + 1/10000 < (19/20)*targetQ (1/10) (1/10) (input a) (attentionPort a) := by
  decide +kernel

/-- RM1.11's strict inner race inequalities, evaluated at each of the
first four pools and paid with the same uniform score allowance. -/
theorem race_checked : ∀ a : Fin 5, a.val < 4 →
    (∀ j, (1/10000 : ℚ) < need j) ∧
    need (winner a) + 1/10000 < (19/20)*targetQ (1/10) (1/10) (input a) (winner a) ∧
    (∀ j : Fin 4, j ≠ winner a → j.val < 2 →
      (need (winner a) + 1/10000) * targetQ (1/10) (1/10) (input a) j <
        (need j - 1/10000) * targetQ (1/10) (1/10) (input a) (winner a)) := by
  decide +kernel

/-- The final pool predicts no act, with a strict all-time score cap. -/
theorem deferral_checked : ∀ j : Fin 4, j.val < 2 →
    targetQ (1/10) (1/10) (input 4) j + values j 0 + 1/10000 < (1/5 : ℚ) := by
  decide +kernel

/-- The fixed unit gives the declared frequencies at the first pool.
At the next pool both a coordinate and the total clear the tolerance gap. -/
theorem calibration_checked :
    (∀ i : Fin 2, (3/2 : ℚ)*targetQ (1/10) (1/10) (input 0) (Fin.castLE (by omega) i) =
      frequency i) ∧
    (1/50 : ℚ) < frequency 0 - (3/2)*targetQ (1/10) (1/10) (input 1) 0 ∧
    (1/25 : ℚ) < 1 - (3/2)*(targetQ (1/10) (1/10) (input 1) 0 +
      targetQ (1/10) (1/10) (input 1) 1) := by
  decide +kernel

/-- Pools increase strictly; the four transition pairs are distinct. -/
theorem pools_ordered : StrictMono pools := by decide +kernel

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)

def trial (a : Fin 5) := experiment admitted G hG (input a) (input_nonneg a)
def ownBox (a : Fin 5) := box admitted G hG (input a) (input_nonneg a)
  (by norm_num) (writers_checked a)
def comparison (a : Fin 5) := ReadWitness.comparison admitted G hG (input a) (input_nonneg a)
  (by norm_num) (writers_checked a) (input a) coarse (input_nonneg a) (supports_checked a)
def output (a : Fin 5) := ReadWitness.output admitted G hG (input a) (input_nonneg a)
  (by norm_num) (writers_checked a) (input a) coarse (input_nonneg a) (supports_checked a)

end
end MindFormal.PreparedLoad
