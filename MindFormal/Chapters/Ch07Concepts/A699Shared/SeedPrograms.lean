import MindFormal.Example.A699Shared.AppendSeed
import MindFormal.Chapters.Ch07Concepts.CoholdingHelpHarmBanks
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.SeedComparisons
noncomputable section
open Set AstraCarried ConceptPreparation
open scoped BigOperators

def helpProgram : BlockProgram 3 where
  length := 1
  level := fun _ ↦ helpActivity
  duration := fun _ ↦ helpDose
  nonnegative := fun _ _ ↦ by norm_num [helpActivity]
  durations_nonnegative := fun _ ↦ helpDose_pos.le
  nonempty := fun _ _ ↦ by norm_num [helpActivity,Fin.sum_univ_three]
  budget := fun _ ↦ by norm_num [helpActivity]

def harmProgram : BlockProgram 4 where
  length := 2
  level := fun k ↦ if k=0 then pairOne else pairTwo
  duration := fun _ ↦ pairDose
  nonnegative := fun k i ↦ by
    split_ifs <;> fin_cases i <;> norm_num [pairOne,pairTwo]
  durations_nonnegative := fun _ ↦ pairDose_pos.le
  nonempty := fun k _ ↦ by
    split_ifs <;> norm_num [pairOne,pairTwo,Fin.sum_univ_four]
  budget := fun i ↦ by
    fin_cases i <;> norm_num [Fin.sum_univ_two,pairOne,pairTwo]

theorem coholdRow_same {N : ℕ} (m β U ai : ℝ) (a w : Fin N → ℝ) (t : ℝ) :
    AstraCarried.coholdRow m β U ai a w t = MindFormal.coholdRow m β U ai a w t := rfl

def helpBank : RelationBank 3 := fun _ ↦ 1/10
def harmfulBank : RelationBank 4 := fun ij ↦ harmBank ij.1 ij.2

theorem help_program_bank (P : Parameters) :
    blockBank (P.withGain 1 (by norm_num)) helpProgram.level helpProgram.duration 0
      helpProgram.length =
      helpBank := by
  funext ij
  simpa [helpProgram,blockBank,AstraCarried.heldBank,Parameters.withGain,helpBank,
    AstraCarried.coholdRow,MindFormal.coholdRow] using
    help_complete_bank ij.1 ij.2

theorem harm_program_bank (P : Parameters) :
    blockBank (P.withGain 1 (by norm_num)) harmProgram.level harmProgram.duration 0
      harmProgram.length =
      harmfulBank := by
  funext ij
  simpa [harmProgram,blockBank,AstraCarried.heldBank,Parameters.withGain,harmfulBank,pairStep,
    AstraCarried.coholdRow,MindFormal.coholdRow] using
    congrFun (congrFun harm_complete_calendar ij.1) ij.2

def helpStart (high : Bool) (D : ℝ) : Fin 3 → ℝ :=
  if high then ![3/100,1/50-D,0] else ![1/1000,1/50-D,0]

def harmStart (high : Bool) (D : ℝ) : Fin 4 → ℝ :=
  if high then ![1/20,0,1/50-D,1/50+D] else ![1/1000,0,1/50-D,1/50+D]

theorem helpStart_bounds (high : Bool) {D : ℝ} (hD : D ∈ Icc 0 (1 / 1000)) (i : Fin 3) :
    helpStart high D i ∈ Icc (0 : ℝ) (1/5) := by
  cases high <;> fin_cases i <;> norm_num [helpStart] <;> constructor <;> linarith [hD.1,hD.2]

theorem harmStart_bounds (high : Bool) {D : ℝ} (hD : D ∈ Icc 0 (1 / 1000)) (i : Fin 4) :
    harmStart high D i ∈ Icc (0 : ℝ) (1/5) := by
  cases high <;> fin_cases i <;> norm_num [harmStart] <;> constructor <;> linarith [hD.1,hD.2]

theorem helpStart_close (high : Bool) {D : ℝ} (hD : 0 ≤ D) :
    ‖helpStart high D-helpStart high 0‖ ≤ D := by
  apply (pi_norm_le_iff_of_nonneg hD).mpr
  intro i
  cases high <;> fin_cases i <;> simp [helpStart,Real.norm_eq_abs,abs_of_nonneg hD]
  all_goals ring_nf
  all_goals simpa only [abs_neg,abs_of_nonneg hD]

theorem harmStart_close (high : Bool) {D : ℝ} (hD : 0 ≤ D) :
    ‖harmStart high D-harmStart high 0‖ ≤ D := by
  apply (pi_norm_le_iff_of_nonneg hD).mpr
  intro i
  cases high <;> fin_cases i <;> simp [harmStart,Real.norm_eq_abs,abs_of_nonneg hD]
  all_goals ring_nf
  all_goals simpa only [abs_neg,abs_of_nonneg hD]

theorem helpStart_nonempty (high : Bool) (D : ℝ) : 0 < ∑ i, helpStart high D i^2 := by
  have h := Finset.single_le_sum (fun (i : Fin 3) _ ↦ sq_nonneg (helpStart high D i))
    (Finset.mem_univ (0 : Fin 3))
  have h0 : 0 < (helpStart high D 0)^2 := by cases high <;> norm_num [helpStart]
  exact h0.trans_le h

theorem harmStart_nonempty (high : Bool) (D : ℝ) : 0 < ∑ i, harmStart high D i^2 := by
  have h := Finset.single_le_sum (fun (i : Fin 4) _ ↦ sq_nonneg (harmStart high D i))
    (Finset.mem_univ (0 : Fin 4))
  have h0 : 0 < (harmStart high D 0)^2 := by cases high <;> norm_num [harmStart]
  exact h0.trans_le h

theorem helpSeed_budget (high : Bool) {D : ℝ} (hD : D ∈ Icc 0 (1 / 1000)) (i : Fin 3) :
    (∑ k : Fin helpProgram.length, helpProgram.level k i)+helpStart high D i ≤ 1 := by
  have h := (helpStart_bounds high hD i).2
  norm_num [helpProgram,helpActivity]
  linarith

theorem harmSeed_budget (high : Bool) {D : ℝ} (hD : D ∈ Icc 0 (1 / 1000)) (i : Fin 4) :
    (∑ k : Fin harmProgram.length, harmProgram.level k i)+harmStart high D i ≤ 1 := by
  have h := (harmStart_bounds high hD i).2
  change (∑ k : Fin 2, (if (k : ℕ)=0 then pairOne else pairTwo) i)+harmStart high D i ≤ 1
  have hs : (∑ k : Fin 2, (if (k : ℕ)=0 then pairOne else pairTwo) i) = (1/5 : ℝ) := by
    fin_cases i <;> norm_num [Fin.sum_univ_two,pairOne,pairTwo]
  rw [hs]
  linarith

def helpSeedProgram (high : Bool) (D : ℝ) (hD : D ∈ Icc 0 (1 / 1000))
    (η : ℝ) (hη : 0 ≤ η) : BlockProgram 3 :=
  appendSeed helpProgram (helpStart high D) (fun i ↦ (helpStart_bounds high hD i).1)
    (helpStart_nonempty high D) (helpSeed_budget high hD) η hη

def harmSeedProgram (high : Bool) (D : ℝ) (hD : D ∈ Icc 0 (1 / 1000))
    (η : ℝ) (hη : 0 ≤ η) : BlockProgram 4 :=
  appendSeed harmProgram (harmStart high D) (fun i ↦ (harmStart_bounds high hD i).1)
    (harmStart_nonempty high D) (harmSeed_budget high hD) η hη

end
end MindFormal.A699Shared.SeedComparisons
