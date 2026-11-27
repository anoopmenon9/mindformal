import MindFormal.Chapters.Ch17.A640Standards.LoadExits

set_option linter.style.header false

namespace MindFormal.A640Standards.HeldPool.Load
noncomputable section
open Set
open scoped NNReal ENNReal

theorem read_antitone {l k z : ℝ} (hl : 0 ≤ l) (hlk : l ≤ k) (hz : 0 ≤ z) :
    read k z ≤ read l z := by
  have hP : 0 < pool l := by unfold pool; linarith
  have hPk : pool l ≤ pool k := by unfold pool; linarith
  have hh := (rise_bounds (ν := 1) (H := 3) (by norm_num) (by norm_num)).1
  unfold read activity
  apply div_le_div_of_nonneg_right _ (by unfold unit; positivity)
  apply mul_le_mul_of_nonneg_left _ hh.le
  apply max_le_max _ le_rfl
  exact sub_le_sub_right (div_le_div_of_nonneg_left hz hP hPk) _

def probabilityError (l : ℝ) := |read l (8/5)-32/49|+|read l 1-17/49|

/-- Clipping cannot restore calibration or the declared tolerance after
the positive-branch root. These are whole outward-load statements. -/
@[clause "19.63" 3]
theorem result_full_probability_19_63_3_L641 {l : ℝ} (hl : 0 ≤ l) :
    (probabilityError l ≤ 1/5 ↔ l ≤ 196/345) ∧
    (read l (8/5)=32/49 ∧ read l 1=17/49 ↔ l=0) := by
  by_cases hb : l < 34/5
  · have h := result_probability_19_63_3_L641 hl hb
    exact ⟨h.2.2.2.2.2.2.2,h.2.2.2.2.2.2.1⟩
  · have h1 : 1 ≤ l := by linarith
    have ha := read_antitone (z := 8/5) (l := 1) (by norm_num) h1 (by norm_num)
    have hc := read_antitone (z := 1) (l := 1) (by norm_num) h1 (by norm_num)
    have hr := result_probability_19_63_3_L641 (l := 1) (by norm_num) (by norm_num)
    have hbase : probabilityError 1 > 1/5 := by
      rw [probabilityError,hr.2.2.2.2.1]
      norm_num [pool]
    have hmono : probabilityError 1 ≤ probabilityError l := by
      unfold probabilityError
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2.2.1),
        abs_of_nonpos (sub_nonpos.mpr hr.2.2.2.1),
        abs_of_nonpos (sub_nonpos.mpr (ha.trans hr.2.2.1)),
        abs_of_nonpos (sub_nonpos.mpr (hc.trans hr.2.2.2.1))]
      linarith
    constructor
    · constructor <;> intro h <;> linarith
    · constructor
      · rintro ⟨h,h'⟩
        have hz : probabilityError l=0 := by simp [probabilityError,h,h']
        linarith
      · intro h; linarith

def raceNeed (d : ℝ) (i : Fin 2) : ℝ := if i=0 then 1/5+d else 1/10+d

/-- The held utility comparison's actual first hit is derived, including
the deadline at every earlier load and the lower-index tie convention. -/
@[clause "19.63" 3]
theorem result_full_utility_19_63_3_L641 {l d : ℝ} (hl : 0 ≤ l)
    (hd : d ∈ Icc (0 : ℝ) (1 / 100)) :
    (∃ t ≤ (3 : ℝ),FirstAt
      (fun j ↦ referenceActivity 1 (max (Worked.exampleSupport j/pool l-1/10) 0) 0)
      (raceNeed d) t 1) ↔ l < 4/5-60*d := by
  have hP : 0 < pool l := by unfold pool; linarith
  have hn : ∀ j,0 < raceNeed d j := by
    intro j; fin_cases j <;> norm_num [raceNeed] <;> linarith [hd.1]
  rw [winner_region_iff Worked.exampleSupport (raceNeed d) (by norm_num) hP
    (by norm_num) (by norm_num) hn]
  simp only [Worked.exampleSupport,raceNeed,Fin.isValue,Fin.reduceEq,ite_false]
  constructor
  · rintro ⟨_,hact,hpair⟩
    have hj : pool l < (8/5 : ℝ)/(1/10) := by norm_num at hact ⊢; linarith
    have hp := hpair 0 (by simpa [Worked.exampleSupport] using hj)
    norm_num [raceMargin,pool] at hp
    rcases hp with ⟨h,hne⟩
    have hn' : (pool l-4)/100+3*d/5 ≠ 0 := by
      intro he
      apply hne
      unfold pool at he
      linarith
    unfold pool at hn'
    rcases lt_or_eq_of_le h with hlt|he
    · linarith
    · exfalso; apply hn'; linarith
  · intro hcut
    have hl4 : pool l < 4 := by unfold pool; linarith [hd.1]
    have hh := (rise_bounds (ν := 1) (H := 3) (by norm_num) (by norm_num)).1
    have hdec := Worked.example_decay
    have he : rise 1 3=1-Real.exp (-3) := by norm_num [rise]
    have ht : (3/20 : ℝ) ≤ 1/pool l-1/10 := by
      have hdiv : (1/4 : ℝ) ≤ 1/pool l :=
        div_le_div_of_nonneg_left (by norm_num) hP hl4.le
      linarith
    have hdeadline : 1/10+d ≤ activity (1/10) (pool l) (rise 1 3) 1 := by
      rw [activity,max_eq_left (by linarith : 0 ≤ 1/pool l-1/10)]
      have hm := mul_le_mul_of_nonneg_left ht hh.le
      rw [he] at hm
      nlinarith [hd.2]
    refine ⟨(awareness_iff (by norm_num) hP hh (by linarith [hd.1])).mp hdeadline,
      by norm_num; linarith,?_⟩
    intro j _
    fin_cases j
    · norm_num [Worked.exampleSupport,raceNeed,raceMargin,pool]
      constructor
      · linarith
      · intro heq; linarith
    · simp [raceMargin]

/-- SM3.4: on the complete nonnegative load path, with the fixed unit
and atom probabilities 32/49 and 17/49, the 1/5 probability-tolerance exit
is 196/345 and the exact-probability exit is zero, including clipped loads. -/
@[clause "19.63" 3]
theorem result_evaluated_exits_19_63_3_L641 :
    FirstExit.outward (fun l ↦ probabilityError l ≤ 1/5)=
      (↑(NNReal.mk (196/345) (by norm_num)) : ℝ≥0∞) ∧
    FirstExit.outward (fun l ↦ read l (8/5)=32/49 ∧ read l 1=17/49)=0 := by
  constructor
  · apply FirstExit.cutoff
    intro l _
    exact (result_full_probability_19_63_3_L641 l.property).1
  · apply FirstExit.immediate
    intro δ hδ
    refine ⟨δ/2,half_pos hδ,half_lt_self hδ,?_⟩
    intro h
    have hz := (result_full_probability_19_63_3_L641
      (show (0 : ℝ) ≤ (δ/2 : ℝ≥0) from (δ/2).property)).2.mp h
    exact (ne_of_gt (show (0 : ℝ) < (δ/2 : ℝ≥0) from half_pos hδ)) hz

end
end MindFormal.A640Standards.HeldPool.Load
