import MindFormal.Chapters.Ch17.A640Standards.WorkedLoad
import MindFormal.Tools.A640Standards.AffineExit

set_option linter.style.header false

namespace MindFormal.A640Standards.HeldPool.Load
noncomputable section
open Set
open scoped NNReal ENNReal

def pool (l : ℝ) := 16/5+l
def unit : ℝ := 49*rise 1 3/80
def read (l z : ℝ) := activity (1/10) (pool l) (rise 1 3) z/unit

theorem read_branch {l z : ℝ} (hl : 0 ≤ l) (hz : pool l / 10 ≤ z) :
    read l z = (80/49 : ℝ)*(z/pool l-1/10) := by
  have hP : 0 < pool l := by unfold pool; linarith
  have hh := (rise_bounds (ν:=1) (H:=3) (by norm_num) (by norm_num)).1
  rw [read,activity_positive_branch hP (by linarith)]
  unfold unit
  field_simp

/-- The two atom errors use one fixed unit and a sum tolerance. The
positive-branch hold is exactly the one printed in SM3.4. -/
@[clause "19.63" 3]
theorem result_probability_19_63_3_L641 {l : ℝ} (hl : 0 ≤ l) (hbranch : l < 34 / 5) :
    read 0 (8/5)=(32/49 : ℝ) ∧ read 0 1=(17/49 : ℝ) ∧
    read l (8/5) ≤ (32/49 : ℝ) ∧ read l 1 ≤ (17/49 : ℝ) ∧
    |read l (8/5)-32/49|+|read l 1-17/49|=
      (65/49 : ℝ)*l/pool l ∧
    1-(read l (8/5)+read l 1)=(65/49 : ℝ)*l/pool l ∧
    (read l (8/5)=(32/49 : ℝ) ∧ read l 1=(17/49 : ℝ) ↔ l=0) ∧
    (|read l (8/5)-32/49|+|read l 1-17/49| ≤ (1/5 : ℝ) ↔ l ≤ 196/345) := by
  have hP : 0 < pool l := by unfold pool; linarith
  have h1 := read_branch (z:=8/5) hl (by unfold pool; linarith)
  have h2 := read_branch (z:=1) hl (by unfold pool; linarith)
  have h10 : read 0 (8/5)=(32/49 : ℝ) := by
    rw [read_branch (by norm_num) (by norm_num [pool])]; norm_num [pool]
  have h20 : read 0 1=(17/49 : ℝ) := by
    rw [read_branch (by norm_num) (by norm_num [pool])]; norm_num [pool]
  have ha : read l (8/5) ≤ (32/49 : ℝ) := by
    rw [h1]; apply (le_of_sub_nonneg ?_)
    field_simp; unfold pool; nlinarith
  have hb : read l 1 ≤ (17/49 : ℝ) := by
    rw [h2]; apply (le_of_sub_nonneg ?_)
    field_simp; unfold pool; nlinarith
  have he : |read l (8/5)-32/49|+|read l 1-17/49|=
      (65/49 : ℝ)*l/pool l := by
    rw [abs_of_nonpos (sub_nonpos.mpr ha),abs_of_nonpos (sub_nonpos.mpr hb),h1,h2]
    field_simp; unfold pool; ring
  refine ⟨h10,h20,ha,hb,he,?_,?_,?_⟩
  · rw [h1,h2]; field_simp; unfold pool; ring
  · constructor
    · rintro ⟨h,_⟩
      rw [h1] at h
      have := (div_eq_iff hP.ne').mp (show (8/5 : ℝ)/pool l=1/2 from by linarith)
      unfold pool at this; linarith
    · rintro rfl; exact ⟨h10,h20⟩
  · rw [he,div_le_iff₀ hP]; unfold pool; constructor <;> intro h <;> linarith

/-- SM3.3: for a positive normalized awareness bar a and nonnegative
added load l, the held time-3 activity with support 1/2 reaches rise(1,3) a
exactly when l is at most (1/2)/(1/10+a)-16/5, including equality. -/
@[clause "19.63" 3]
theorem result_logic_19_63_3_L641 {a : ℝ} (ha : 0 < a) (l : ℝ≥0) :
    rise 1 3*a ≤ activity (1/10) (pool l) (rise 1 3) (1/2) ↔
      (l : ℝ) ≤ (1/2)/(1/10+a)-16/5 := by
  have hh := (rise_bounds (ν:=1) (H:=3) (by norm_num) (by norm_num)).1
  have hP : 0 < pool l := by unfold pool; positivity
  rw [awareness_iff (by norm_num) hP hh (mul_pos hh ha)]
  have he : rise 1 3*a/rise 1 3=a := mul_div_cancel_left₀ a hh.ne'
  rw [he]; unfold pool; constructor <;> intro h <;> linarith

/-- SM3.5: at any real load and common action-bar increment d, the
displayed two-output comparison margin is (pool-4)/100+3 d/5 and vanishes
exactly at load 4/5-60 d. The first-winner transfer is proved separately. -/
@[clause "19.63" 3]
theorem result_race_19_63_3_L641 (l d : ℝ) :
    raceMargin (1/10) (pool l) (8/5) 1 (1/5+d) (1/10+d)=
      (pool l-4)/100+3*d/5 ∧
    (raceMargin (1/10) (pool l) (8/5) 1 (1/5+d) (1/10+d)=0 ↔ l=4/5-60*d) := by
  constructor
  · unfold raceMargin; ring
  · unfold raceMargin pool; constructor <;> intro h <;> linarith

/-- The same semantics, unit, tolerance and utility give the three
printed orders. Exact probability has a separate immediate exit. -/
@[clause "19.63" 3]
theorem result_table_19_63_3_L641 :
    (1/2 : ℝ)/(1/10+1/25)-16/5=13/35 ∧
    (1/2 : ℝ)/(1/10+1/100)-16/5=74/55 ∧
    (16/5 : ℝ)*49*(1/5)/(65-49*(1/5))=196/345 ∧
    (4/5 : ℝ)-60*(1/100)=1/5 ∧
    (13/35 : ℝ)<196/345 ∧ (196/345 : ℝ)<4/5 ∧
    (4/5 : ℝ)<74/55 ∧ (1/5 : ℝ)<13/35 ∧
    passageTime 1 ((8/5 : ℝ)/4-1/10) 0 (1/5)=Real.log 3 ∧
    passageTime 1 ((8/5 : ℝ)/(17/5)-1/10) 0 (21/100)=Real.log (30/13) ∧
    Real.log (3 : ℝ)<3 ∧ Real.log ((30 : ℝ)/13)<3 := by
  have he : (3 : ℝ)<Real.exp 3 := by
    have h := Real.add_one_lt_exp (show (3 : ℝ)≠0 by norm_num)
    linarith
  have hlog := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ)<3)).mpr he
  have hlog' := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ)<30/13)).mpr
    (lt_trans (by norm_num : (30 : ℝ)/13<3) he)
  norm_num [passageTime,hlog,hlog']

end
end MindFormal.A640Standards.HeldPool.Load
