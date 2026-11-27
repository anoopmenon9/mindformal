import MindFormal.Chapters.Ch17.A640Standards.ExitValues

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set A640Standards A640Standards.HeldPool A640Standards.HeldPool.Load
open scoped NNReal ENNReal

/-- These four tests use the one printed load path, unit and action instrument. -/
def loadLogic (a : ℝ) (l : ℝ≥0) : Prop :=
  rise 1 3 * a ≤ activity (1/10) (Load.pool l) (rise 1 3) (1/2)
def loadProbability (l : ℝ≥0) : Prop := probabilityError l ≤ 1/5
def loadExact (l : ℝ≥0) : Prop := read l (8/5)=32/49 ∧ read l 1=17/49
def loadUtility (d : ℝ) (l : ℝ≥0) : Prop :=
  ∃ t ≤ (3 : ℝ), FirstAt
    (fun j ↦ referenceActivity 1 (max (Worked.exampleSupport j / Load.pool l - 1/10) 0) 0)
    (raceNeed d) t 1

private theorem logic_value {a : ℝ} (ha : 0 < a)
    (hp : 0 < (1 / 2 : ℝ) / (1 / 10 + a) - 16 / 5) :
    FirstExit.outward (loadLogic a) =
      ENNReal.ofReal ((1/2 : ℝ)/(1/10+a)-16/5) := by
  change (FirstExit.outward (fun l ↦ rise 1 3 * a ≤
    activity (1/10) (Load.pool l) (rise 1 3) (1/2))) = _
  rw [result_logic_exit_value_19_63_3_L641 ha hp]
  congr 1
  exact (Real.toNNReal_of_nonneg hp.le).symm

private theorem utility_value {d : ℝ} (hd : d ∈ Icc (0 : ℝ) (1 / 100)) :
    FirstExit.outward (loadUtility d) = ENNReal.ofReal ((4/5 : ℝ)-60*d) := by
  unfold loadUtility
  rw [result_utility_exit_value_19_63_3_L641 hd]
  congr 1
  exact (Real.toNNReal_of_nonneg (show 0 ≤ (4/5 : ℝ)-60*d by linarith [hd.2])).symm

/-- SM3.3--SM3.5, as one comparison. Every nonnegative load uses the
actual clipped held-support activity, fixed h=1-exp(-3), unit 49h/80,
atom probabilities (32/49,17/49), sum tolerance 1/5 and utility preferring
port 2. The first-act test includes the time-3 deadline and native priority
at ties. All three rows identify the logical, tolerant-probability and
utility exits together; exact probability exits immediately in each.
This is the explicitly held comparison, not a claim of unrestricted
acquisition or of four arbitrary permutations. -/
@[clause "19.63" 3]
theorem result_19_63_3_L655 :
    (∀ l : ℝ≥0, ∀ z : ℝ,
      read l z = rise 1 3 * max (z/(16/5+l)-1/10) 0 / (49*rise 1 3/80)) ∧
    (∀ l : ℝ≥0, (loadProbability l ↔ (l : ℝ) ≤ 196/345) ∧
      (loadExact l ↔ l=0)) ∧
    (∀ l : ℝ≥0, (l : ℝ)<34/5 →
      probabilityError l=(65/49 : ℝ)*(l : ℝ)/(16/5+l) ∧
      1-(read l (8/5)+read l 1)=(65/49 : ℝ)*(l : ℝ)/(16/5+l)) ∧
    (∀ a : ℝ, 0<a → ∀ l : ℝ≥0,
      loadLogic a l ↔ (l : ℝ) ≤ (1/2)/(1/10+a)-16/5) ∧
    (∀ d ∈ Icc (0 : ℝ) (1/100), ∀ l : ℝ≥0,
      loadUtility d l ↔ (l : ℝ)<4/5-60*d) ∧
    FirstExit.outward loadExact=0 ∧
    FirstExit.outward loadProbability=ENNReal.ofReal (196/345 : ℝ) ∧
    (FirstExit.outward (loadLogic (1/25))=ENNReal.ofReal (13/35 : ℝ) ∧
      FirstExit.outward (loadUtility 0)=ENNReal.ofReal (4/5 : ℝ) ∧
      FirstExit.outward (loadLogic (1/25)) < FirstExit.outward loadProbability ∧
      FirstExit.outward loadProbability < FirstExit.outward (loadUtility 0)) ∧
    (FirstExit.outward (loadLogic (1/100))=ENNReal.ofReal (74/55 : ℝ) ∧
      FirstExit.outward loadProbability < FirstExit.outward (loadUtility 0) ∧
      FirstExit.outward (loadUtility 0) < FirstExit.outward (loadLogic (1/100))) ∧
    (FirstExit.outward (loadUtility (1/100))=ENNReal.ofReal (1/5 : ℝ) ∧
      FirstExit.outward (loadUtility (1/100)) < FirstExit.outward (loadLogic (1/25)) ∧
      FirstExit.outward (loadLogic (1/25)) < FirstExit.outward loadProbability) ∧
    passageTime 1 ((8/5 : ℝ)/4-1/10) 0 (1/5)=Real.log 3 ∧
    passageTime 1 ((8/5 : ℝ)/(17/5)-1/10) 0 (21/100)=Real.log (30/13) ∧
    Real.log (3 : ℝ)<3 ∧ Real.log ((30 : ℝ)/13)<3 := by
  have hP : FirstExit.outward loadProbability=ENNReal.ofReal (196/345 : ℝ) ∧
      FirstExit.outward loadExact=0 := by
    constructor
    · unfold loadProbability
      rw [result_evaluated_exits_19_63_3_L641.1]
      congr 1
      exact (Real.toNNReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 196/345)).symm
    · exact result_evaluated_exits_19_63_3_L641.2
  have hD := logic_value (a := 1/25) (by norm_num) (by norm_num)
  have hD' := logic_value (a := 1/100) (by norm_num) (by norm_num)
  have hU := utility_value (d := 0) (by norm_num)
  have hU' := utility_value (d := 1/100) (by norm_num)
  norm_num at hD hD' hU hU'
  refine ⟨fun _ _ ↦ rfl, ?_, ?_, ?_, ?_, hP.2, hP.1, ?_, ?_, ?_, ?_⟩
  · intro l
    have h := result_full_probability_19_63_3_L641 l.property
    exact ⟨h.1, h.2.trans (by simp)⟩
  · intro l hl
    have h := result_probability_19_63_3_L641 l.property hl
    exact ⟨h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  · intro a ha l
    exact result_logic_19_63_3_L641 ha l
  · intro d hd l
    exact result_full_utility_19_63_3_L641 l.property hd
  · refine ⟨hD,hU,?_,?_⟩ <;> simp only [hD,hP.1,hU] <;> norm_num
  · refine ⟨hD',?_,?_⟩ <;> simp only [hP.1,hU,hD'] <;> norm_num
  · refine ⟨hU',?_,?_⟩ <;> simp only [hU',hD,hP.1] <;> norm_num
  · exact result_table_19_63_3_L641.2.2.2.2.2.2.2.2

end
end MindFormal.A654StandardsWhole
