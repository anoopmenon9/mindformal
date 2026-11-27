import MindFormal.Example.A695LogicPaper.TC7ReadControls
import MindFormal.Run.A695LogicPaper.TC7TruncatedCalibration

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests
open scoped BigOperators

def armSign (continued : Bool) : ℝ := if continued then 1 else -1

def armRow (continued : Bool) (i j : Fin 6) : ℝ :=
  mindRelation (smallState 0) i j+if j=2 then (if continued then cueGain i else 0) else 0

theorem midpoint_arm (continued : Bool) (i j : Fin 6) :
    midpointRow i j+(if j=2 then armSign continued*cueGain i/2 else 0)=
      armRow continued i j := by
  unfold midpointRow armRow armSign
  split_ifs <;> ring

/-- The common read input leaves the retained cue difference in the
transformed input. All other columns and actual activities are charged. -/
theorem calibrated_read_error (continued : Bool) (W : Fin 6 → Fin 6 → ℝ)
    (x : Fin 6 → ℝ) {ε ν p t e d D ρ : ℝ}
    (hε : ε∈Ioc (0 : ℝ) (1/100)) (hν : 0 ≤ ν) (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (i : Fin 6) (hi : i.val<3) (hW : ∀ j,|W i j| ≤ 8)
    (hactive : ∀ j : Fin 6,j.val<3 → |W i j-armRow continued i j| ≤ ρ)
    (hx : ∀ j,x j∈Icc (0 : ℝ) 2) (hS : ∑ j,x j ≤ 12)
    (hxy : ∀ j,|x j-readReference ν (max (t-p) 0) j| ≤ 3*D)
    (he : |e| ≤ d) :
    |ε*max (calibratedRead ε ν p t i+e+∑ j,W i j*x j) 0-
      (readBase i+ε*(armSign continued*cueGain i/2)*x 2)| ≤
        ε*(d+288*D+12*ρ) := by
  have hquiet (j : Fin 6) (hj : 3 ≤ j.val) : x j ≤ 3*D := by
    have h := (abs_le.mp (hxy j)).2
    rw [read_reference_inactive ν (max (t-p) 0) j hj] at h
    linarith
  have hgain : |armSign continued*cueGain i/2| ≤ 2 := by
    have h := cue_gain_bound i
    cases continued <;> norm_num [armSign,abs_div,abs_mul] <;> linarith
  have hprod : |(armSign continued*cueGain i/2)*x 2| ≤ 4 := by
    rw [abs_mul,abs_of_nonneg (hx 2).1]
    exact (mul_le_mul_of_nonneg_right hgain (hx 2).1).trans (by nlinarith [(hx 2).2])
  have hbase : 2 ≤ readBase i := by fin_cases i <;> norm_num [readBase] at *
  have hpositive : 0 ≤ readBase i+ε*(armSign continued*cueGain i/2)*x 2 := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hprod).1 hε.1.le
    nlinarith [hε.2]
  have hcal := (calibrated_read_bounds hε hν p t i).2 hi
  have hc := truncated_calibration (W i) (midpointRow i) x
    (readReference ν (max (t-p) 0)) hε.1 hD hρ (midpoint_row_bound i) hW
    (fun j hj ↦ by rw [midpoint_arm]; exact hactive j hj)
    (fun j ↦ (hx j).1) hS hxy hquiet he hpositive
  have hu : calibratedRead ε ν p t i=readBase i/ε-
      ∑ j,midpointRow i j*readReference ν (max (t-p) 0) j := by linarith
  rw [hu]
  exact hc

/-- The calibration error budget is paid after the positive wrong cue
gain is fixed; reducing the transform scale preserves that separation. -/
theorem read_error_budget {ε ρ : ℝ}
    (hε : ε∈Ioc (0 : ℝ) (1/10000000000))
    (hρ : ρ∈Icc (0 : ℝ) (cueGain 0/1000000)) :
    ε*((focusDrive : ℝ)+288*(ε*cueGain 0)+12*ρ) ≤ ε*cueGain 0/10000 := by
  have hg := cue_gain_margins.2.2
  have hgpos : 0<cueGain 0 := by
    have h := cue_gain_margins.1
    linarith [cue_gain_margins.2.1]
  have hεg := mul_le_mul_of_nonneg_right hε.2 hgpos.le
  have hρg := hρ.2
  apply (mul_le_mul_of_nonneg_left (show
    (focusDrive : ℝ)+288*(ε*cueGain 0)+12*ρ ≤ cueGain 0/10000 by
      norm_num [writeGain,focusDrive] at hg ⊢
      nlinarith) hε.1.le).trans_eq
  ring

/-- Every inactive contributor is suppressed before the full pool is
evaluated. Its signed cue inhibition and all remaining columns are kept. -/
theorem inactive_read_zero (W x : Fin 6 → ℝ) {ε e M D : ℝ}
    (hM : 0 ≤ M) (hMD : M*D ≤ 1/250)
    (he : e ≤ (focusDrive : ℝ)) (hx : ∀ j,0 ≤ x j)
    (hx0 : x 0 ≤ 1/5) (hx1 : x 1 ≤ 1/5) (hx2 : 1/2 ≤ x 2)
    (hquiet : ∀ j : Fin 6,3 ≤ j.val → x j ≤ 3*D)
    (hw0 : W 0 ≤ 13/100) (hw1 : W 1 ≤ 13/100) (hw2 : W 2 ≤ -3/4)
    (hw : ∀ j : Fin 6,3 ≤ j.val → |W j| ≤ M) :
    ε*max (e+∑ j,W j*x j) 0=0 := by
  have h0 := mul_le_mul_of_nonneg_right hw0 (hx 0)
  have h1 := mul_le_mul_of_nonneg_right hw1 (hx 1)
  have h2 := mul_le_mul_of_nonneg_right hw2 (hx 2)
  have haux (j : Fin 6) (hj : 3 ≤ j.val) : W j*x j ≤ 3*(M*D) := by
    have h := mul_le_mul_of_nonneg_right (le_abs_self (W j) |>.trans (hw j hj)) (hx j)
    have hb := mul_le_mul_of_nonneg_left (hquiet j hj) hM
    nlinarith
  have hneg : e+∑ j,W j*x j ≤ 0 := by
    norm_num [Fin.sum_univ_succ]
    norm_num [focusDrive] at he
    nlinarith [haux 3 (by decide),haux 4 (by decide),haux 5 (by decide)]
  rw [max_eq_right hneg,mul_zero]

theorem read_reference_response (ν t : ℝ)
    (i : Fin 6) (hi : i.val<2) : readReference ν t i ≤ (3/20 : ℝ) := by
  have he := (Real.exp_pos (-(ν*t))).le
  fin_cases i <;> norm_num [readReference,readLevel,readInitial,referenceActivity] at *
  all_goals nlinarith

/-- The auxiliary cue inhibition is present in the actual common start,
and the unused active columns are ordinary positive equilibrium weights. -/
theorem auxiliary_start_coefficients (i : Fin 6) (hi : 3 ≤ i.val) :
    mindRelation (smallState 0) i 0 ≤ 3/25 ∧
    mindRelation (smallState 0) i 1 ≤ 3/25 ∧
    mindRelation (smallState 0) i 2 ≤ -(4/5 : ℝ) := by
  have he := Real.add_one_le_exp (-(1/2 : ℝ)*tc7Levels i*(1/2))
  have heq0 := (equilibrium_coefficients i 0).2
  have heq1 := (equilibrium_coefficients i 1).2
  have heq2 := (equilibrium_coefficients i 2).2
  change _ ∧ _ ∧ equilibriumRow (1/2) tc7Levels (examinationDrives i) (tc7Levels i) 2+
    retainedPerturbation i 2*Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i*0) ≤ -(4/5 : ℝ)
  have hδ (j : Fin 6) : retainedPerturbation i j=
      twoColumnDeficit tc7Levels 2 3 1 j*Real.exp (-(1/2 : ℝ)*tc7Levels i*(1/2)) := by
    fin_cases i <;> norm_num [retainedPerturbation,fullDeficit] at *
  have h0 : retainedPerturbation i 0=0 := by rw [hδ]; norm_num [twoColumnDeficit]
  have h1 : retainedPerturbation i 1=0 := by rw [hδ]; norm_num [twoColumnDeficit]
  have h2 : retainedPerturbation i 2=-Real.exp (-(1/2 : ℝ)*tc7Levels i*(1/2)) := by
    rw [hδ]
    norm_num [twoColumnDeficit]
  constructor
  · change equilibriumRow (1/2) tc7Levels (examinationDrives i) (tc7Levels i) 0+_ ≤ _
    simp only [h0,zero_mul,add_zero]
    exact heq0
  · constructor
    · change equilibriumRow (1/2) tc7Levels (examinationDrives i) (tc7Levels i) 1+_ ≤ _
      simp only [h1,zero_mul,add_zero]
      exact heq1
    · rw [h2]
      simp only [mul_zero,Real.exp_zero,mul_one]
      fin_cases i <;> norm_num [tc7Levels] at *
      all_goals linarith

end
end MindFormal.A695LogicPaper.TC7
