import MindFormal.Example.A695LogicPaper.TC7LinkMargins
import MindFormal.Run.A695LogicPaper.TC7ReadCoarse
import MindFormal.Run.A695LogicPaper.TC7CalibrationErrors

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests
open scoped BigOperators

def readInitial (i : Fin 6) : ℝ := if i=2 then 99/100 else 0

def readReference (ν t : ℝ) (i : Fin 6) : ℝ :=
  referenceActivity ν (readLevel i) (readInitial i) t

theorem read_reference_bounds {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (i : Fin 6) :
    readReference ν t i∈Icc (0 : ℝ) 1 := by
  have he0 := (Real.exp_pos (-(ν*t))).le
  have he1 := Real.exp_le_one_iff.mpr (show -(ν*t) ≤ 0 by nlinarith)
  fin_cases i <;> norm_num [readReference,readInitial,readLevel,referenceActivity]
  all_goals constructor <;> nlinarith

theorem read_reference_cue {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    readReference ν t 2∈Icc (3/5 : ℝ) (99/100) := by
  have he0 := (Real.exp_pos (-(ν*t))).le
  have he1 := Real.exp_le_one_iff.mpr (show -(ν*t) ≤ 0 by nlinarith)
  norm_num [readReference,readInitial,readLevel,referenceActivity]
  constructor <;> nlinarith

theorem read_reference_inactive (ν t : ℝ) (i : Fin 6) (hi : 3 ≤ i.val) :
    readReference ν t i=0 := by
  fin_cases i <;> norm_num [readReference,readInitial,readLevel,referenceActivity] at *

theorem cue_gain_bound (i : Fin 6) : |cueGain i| ≤ 4 := by
  exact (abs_sub _ _).trans (by
    linarith [small_state_matrix_bound (by norm_num : (0 : ℝ) ≤ 1) i 2,
      small_state_matrix_bound (le_refl (0 : ℝ)) i 2])

theorem cue_gain_cue : cueGain 2=0 := by
  rw [cueGain,cue_increment]
  norm_num [fullDeficit]

def midpointRow (i j : Fin 6) : ℝ :=
  mindRelation (smallState 0) i j+if j=2 then cueGain i/2 else 0

theorem midpoint_row_bound (i j : Fin 6) : |midpointRow i j| ≤ 4 := by
  have h := small_state_matrix_bound (le_refl (0 : ℝ)) i j
  unfold midpointRow
  split_ifs
  · exact (abs_add_le _ _).trans (by
      rw [abs_div]
      norm_num only [abs_of_pos (by norm_num : (0 : ℝ)<2)]
      linarith [cue_gain_bound i])
  · simpa only [add_zero] using h.trans (by norm_num : (2 : ℝ) ≤ 4)

/-- One common deterministic read input is calibrated halfway between the
retained cue coefficients. Its nonnegative clipping makes a total physical
world input, and is proved inactive in the actual read. -/
def calibratedRead (ε ν p t : ℝ) (i : Fin 6) : ℝ :=
  if i.val<3 then
    max (readBase i/ε-∑ j,midpointRow i j*readReference ν (max (t-p) 0) j) 0
  else 0

theorem calibrated_read_continuous (ε ν p : ℝ) : Continuous (calibratedRead ε ν p) := by
  apply continuous_pi
  intro i
  unfold calibratedRead readReference referenceActivity
  split_ifs <;> fun_prop

theorem calibrated_read_nonnegative (ε ν p t : ℝ) (i : Fin 6) :
    0 ≤ calibratedRead ε ν p t i := by
  unfold calibratedRead
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem calibrated_read_bounds {ε ν : ℝ} (hε : ε∈Ioc (0 : ℝ) (1/100))
    (hν : 0 ≤ ν) (p t : ℝ) (i : Fin 6) :
    calibratedRead ε ν p t i ≤ 9/ε+24 ∧
      (i.val<3 → calibratedRead ε ν p t i+
        (∑ j,midpointRow i j*readReference ν (max (t-p) 0) j)=readBase i/ε) := by
  have hx (j : Fin 6) := read_reference_bounds hν (le_max_right (t-p) 0) j
  have hsum : (∑ j,readReference ν (max (t-p) 0) j) ≤ (6 : ℝ) := calc
    _ ≤ ∑ _ : Fin 6,(1 : ℝ) := Finset.sum_le_sum (fun j _ ↦ (hx j).2)
    _ = _ := by norm_num
  have hp := row_prediction_bound (midpointRow i)
    (readReference ν (max (t-p) 0)) (by norm_num : (0 : ℝ) ≤ 4)
    (midpoint_row_bound i) (fun j ↦ (hx j).1) hsum
  by_cases hi : i.val<3
  · have hbase : 2 ≤ readBase i ∧ readBase i ≤ 9 := by
      fin_cases i <;> norm_num [readBase] at *
    have hlo : 24<readBase i/ε := (lt_div_iff₀ hε.1).mpr (by nlinarith [hε.2,hbase.1])
    have hactive : 0 ≤ readBase i/ε-
        ∑ j,midpointRow i j*readReference ν (max (t-p) 0) j := by
      linarith [(abs_le.mp hp).2]
    have hupper := div_le_div_of_nonneg_right hbase.2 hε.1.le
    simp only [calibratedRead,ite_true,hi,max_eq_left hactive]
    exact ⟨by linarith [(abs_le.mp hp).1],fun _ ↦ by ring⟩
  · simp only [calibratedRead,hi,ite_false,false_implies,and_true]
    positivity [hε.1]

end
end MindFormal.A695LogicPaper.TC7
