import MindFormal.Example.A695LogicPaper.TC7SmallGainMind

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests
open scoped BigOperators

def smallState (t : ℝ) : MindState (Fin 6) 1 Unit Unit :=
  tc7State writeGain (1/2) tc7Levels examinationDrives retainedPerturbation t

def cueGain (i : Fin 6) : ℝ :=
  mindRelation (smallState 1) i 2-mindRelation (smallState 0) i 2

/-- The exact examination cue increment, with its compensated context
column and both writers retained. -/
theorem cue_increment (i : Fin 6) (t : ℝ) :
    mindRelation (smallState t) i 2-mindRelation (smallState 0) i 2=
      fullDeficit i*Real.exp (-(1/2 : ℝ)*tc7Levels i*(1/2))*
        (1-Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i*t)) := by
  have hδ : retainedPerturbation i 2=
      -(fullDeficit i*Real.exp (-(1/2 : ℝ)*tc7Levels i*(1/2))) := by
    rw [retainedPerturbation,twoColumnDeficit_cue tc7Levels (by decide)]
    ring
  exact compensatedRow_increment writeGain (1/2) tc7Levels (examinationDrives i)
    (tc7Levels i) (retainedPerturbation i) 2 hδ t

private theorem exp_increment_bounds {z : ℝ} (hz : z∈Icc (0 : ℝ) (1/2)) :
    z/2 ≤ 1-Real.exp (-z) ∧ 1-Real.exp (-z) ≤ z := by
  have hp := Real.add_one_le_exp z
  have hn := Real.add_one_le_exp (-z)
  have hi : Real.exp z*Real.exp (-z)=1 := by rw [← Real.exp_add]; simp
  have hm := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-z)).le
  have hh : (1/2 : ℝ) ≤ Real.exp (-z) := by linarith [hz.2]
  rw [hi] at hm
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hh hz.1]
  · linarith

/-- Positive correct strengthening is retained, and the wrong increment
has an explicit strict contrast before any relaxation rate is chosen. -/
theorem cue_gain_margins :
    0<cueGain 1 ∧ 10*cueGain 1 ≤ cueGain 0 ∧
      (writeGain : ℝ)/1000000 ≤ cueGain 0 := by
  have h0 := exp_increment_bounds (z:=(writeGain : ℝ)*(1/2)*tc7Levels 0)
    (by norm_num [writeGain,tc7Levels])
  have h1 := exp_increment_bounds (z:=(writeGain : ℝ)*(1/2)*tc7Levels 1)
    (by norm_num [writeGain,tc7Levels])
  simp only [← neg_mul] at h0 h1
  have hret0 : (1/2 : ℝ) ≤ Real.exp (-(1/2 : ℝ)*tc7Levels 0*(1/2)) := by
    have h := Real.add_one_le_exp (-(1/2 : ℝ)*tc7Levels 0*(1/2))
    norm_num [tc7Levels] at h ⊢
    linarith
  have hret1 : Real.exp (-(1/2 : ℝ)*tc7Levels 1*(1/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num [tc7Levels])
  have hprod0 := mul_le_mul hret0 h0.1
    (by norm_num [writeGain,tc7Levels]) (Real.exp_pos _).le
  have hprod1 := mul_le_mul hret1 h1.2
    (by nlinarith [h1.1] : 0 ≤ 1-Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels 1))
    (by norm_num)
  have he : 0<1-Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels 1) := by
    have h := Real.exp_lt_one_iff.mpr
      (show -(writeGain : ℝ)*(1/2)*tc7Levels 1<0 by norm_num [writeGain,tc7Levels])
    linarith
  have hpos : 0<cueGain 1 := by
    rw [cueGain,cue_increment]
    norm_num only [mul_one,fullDeficit,Fin.one_eq_zero_iff,Fin.isValue,ite_false,ite_true]
    exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) he
  have hlo : (writeGain : ℝ)/1000000 ≤ cueGain 0 := by
    rw [cueGain,cue_increment]
    norm_num only [fullDeficit,ite_true,Fin.isValue,mul_one]
    norm_num [writeGain,tc7Levels] at hprod0 ⊢
    nlinarith
  have hhi : cueGain 1 ≤ (writeGain : ℝ)/10000000 := by
    rw [cueGain,cue_increment]
    norm_num only [fullDeficit,Fin.one_eq_zero_iff,Fin.isValue,ite_false,ite_true,mul_one]
    norm_num [writeGain,tc7Levels] at hprod1 ⊢
    nlinarith
  exact ⟨hpos,by linarith, hlo⟩

/-- Every full equilibrium coefficient is positive and below the largest
reference activity; no row, including instruction and primary, is omitted. -/
theorem equilibrium_coefficients (i j : Fin 6) :
    equilibriumRow (1/2) tc7Levels (examinationDrives i) (tc7Levels i) j∈
      Icc (0 : ℝ) (3/25) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [equilibriumRow,squareMass,tc7Levels,examinationDrives,focusDrive,
      Fin.sum_univ_succ]

/-- The complete examination coefficient array has a finite bound
independent of both relaxation rates and of the transform scale. -/
theorem small_state_matrix_bound {t : ℝ} (ht : 0 ≤ t) (i j : Fin 6) :
    |mindRelation (smallState t) i j| ≤ 2 := by
  have hx := (tc7Levels_properties.1 i).le
  have hret : Real.exp (-(1/2 : ℝ)*tc7Levels i*(1/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have htime : Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hm : 0 ≤ (writeGain : ℝ) := by norm_num [writeGain]
      nlinarith [mul_nonneg (mul_nonneg hm hx) ht])
  have hδ : |twoColumnDeficit tc7Levels 2 3 (fullDeficit i) j| ≤ (4/3 : ℝ) := by
    fin_cases i <;> fin_cases j <;>
      norm_num [twoColumnDeficit,tc7Levels,fullDeficit]
  have hd : |retainedPerturbation i j| ≤ (4/3 : ℝ) := by
    rw [retainedPerturbation,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hret (abs_nonneg _)).trans (by linarith)
  have hc := equilibrium_coefficients i j
  have hp : |retainedPerturbation i j*Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i*t)| ≤
      (4/3 : ℝ) := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left htime (abs_nonneg _)).trans (by linarith)
  change |equilibriumRow (1/2) tc7Levels (examinationDrives i) (tc7Levels i) j+
    retainedPerturbation i j*Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i*t)| ≤ 2
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hc.1]; linarith [hc.2])

end
end MindFormal.A695LogicPaper.TC7
