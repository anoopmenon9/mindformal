import MindFormal.Example.PageRun
import MindFormal.Chapters.Ch10.WriterBudget

set_option linter.style.header false
set_option linter.style.whitespace false

/-! A compatible six-content primitive family for the NG1 construction.
The lexical predictor is declared entering experience. The tested cue link
starts at zero. No learned negative link, reference, probability or native
record is a field of the family. Those remain separate proof obligations. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal

abbrev Content := Fin 6
abbrev Coord := CoordinateIndex Content 2 Unit Unit

def checkPort : Content := 0
def thought : Content := 1
def token : Content := 2
def negativeWord : Content := 3
def negativeThought : Content := 4
def donePort : Content := 5

/-- The same coefficients apply to every teaching, token and checking
calendar. The parameter scales positive noise and the live value effects. -/
def parameters (ε : ℝ) (hε : 0 < ε) : PageFamily.Parameters 6 where
  activity := {
    ν := 1
    σ := 1
    g := 1/20
    ν_pos := by norm_num
    σ_pos := by norm_num
    g_pos := by norm_num
    g_lt_one := by norm_num }
  a := ε
  m := ε
  s := ε^2
  rate := 1
  β := 1/2
  awareness := 1/5
  attention := 2/5
  action := 3/5
  pause := fun _ ↦ 1/5
  outputs := fun i ↦ decide (i=checkPort ∨ i=thought ∨ i=negativeThought ∨ i=donePort)
  saturated := false
  κ := PageDelivery.roleDelivery
  a_pos := hε
  m_pos := hε
  s_pos := sq_pos_of_pos hε
  rate_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := by norm_num
  attention_nonneg := by norm_num
  action_nonneg := by norm_num
  pause_pos := fun _ ↦ by norm_num
  κ_nonnegative := PageDelivery.roleDelivery_nonnegative

def mind (ε : ℝ) (hε : 0 < ε) : EquationInstance 6 2 Unit Unit Coord :=
  PageFamily.mind (parameters ε hε)

theorem admission (ε : ℝ) (hε : 0 < ε) : InstanceAdmission (mind ε hε) :=
  PageFamily.admission (parameters ε hε)

theorem unequal_rates (ε : ℝ) (hε : 0 < ε) :
    (mind ε hε).η 0=1 ∧ (mind ε hε).η 1=2 ∧ (mind ε hε).η 0 ≠ (mind ε hε).η 1 := by
  norm_num [mind,PageFamily.mind]

theorem positive_rows (ε : ℝ) (hε : 0 < ε)
    (z : InstanceArguments 6 2 Unit Unit) :
    (∀ i,0 < (mind ε hε).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i j,0 < (mind ε hε).amplitude z (.inl (i,j)) (.inl (i,j))) ∧
    (∀ i b t,0 < (mind ε hε).amplitude z (.inr (.inr (.inl (i,b,t))))
      (.inr (.inr (.inl (i,b,t))))) :=
  PageFamily.noise_positive (parameters ε hε) z

theorem nonconstant_gain (ε : ℝ) (hε : 0 < ε) :
    (mind ε hε).gain 0 < (mind ε hε).gain (fun _ _ ↦ 1) :=
  PageFamily.gain_nonconstant hε

theorem full_delivery (ε : ℝ) (hε : 0 < ε)
    (u : {i : Content // i ∈ Finset.univ} → ℝ) (hu : 0 ≤ u)
    (hne : PageFamily.primaryInput u ≠ 0) :
    ∀ b,0 < (mind ε hε).delivery u b :=
  PageDelivery.roleDelivery_positive (PageFamily.primaryInput u)
    (fun i ↦ hu ⟨i,Finset.mem_univ i⟩) hne

def startActivity (i : Content) : ℝ :=
  if i=checkPort then 1 else if i=thought then 1/4 else
    if i=token then 1/2 else if i=negativeWord then 1/4 else 0

def enteringRelation (i j : Content) : ℝ :=
  if i=thought ∧ (j=checkPort ∨ j=token) then 2 else 0

/-- The entering positive predictor and lexical mapping are explicit P/E
data. This start does not purport to acquire those positive links. -/
def start : PhysicalState 6 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => enteringRelation i j
    | .inr (.inl i) => startActivity i
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (i,_))) => startActivity i,
    by constructor
       · intro i
         change 0 ≤ startActivity i
         unfold startActivity
         split_ifs <;> norm_num
       · intro i l
         change 0 ≤ startActivity i
         unfold startActivity
         split_ifs <;> norm_num⟩

theorem start_activity (i : Content) : mindActivity start.val i = startActivity i := rfl
theorem start_relation (i j : Content) : mindRelation start.val i j = enteringRelation i j := rfl
theorem start_trace (i : Content) (l : Unit) : mindTrace start.val i l = startActivity i := rfl
theorem start_value (i : Content) (b : Fin 2) (t : Unit) : mindValue start.val i b t=0 := rfl

theorem tested_link_zero : mindRelation start.val thought negativeWord=0 := by
  norm_num [start_relation,enteringRelation,thought,negativeWord,checkPort,token]

theorem lexical_link_positive : 0 < mindRelation start.val thought token := by
  norm_num [start_relation,enteringRelation,thought,token]

theorem predictor_link_positive : 0 < mindRelation start.val thought checkPort := by
  norm_num [start_relation,enteringRelation,thought,checkPort]

theorem other_prediction_at_start : otherPrediction start.val thought negativeWord=3 := by
  norm_num [otherPrediction,start_relation,start_activity,enteringRelation,
    startActivity,thought,negativeWord,checkPort,token,Fin.sum_univ_succ,
    Finset.sum_erase_eq_sub]

theorem start_awareness :
    (1/5:ℝ) ≤ mindActivity start.val thought ∧
      mindActivity start.val negativeThought < 1/5 := by
  norm_num [start_activity,startActivity,thought,negativeThought,checkPort,token,negativeWord]

/-- No implication from low Q to a negative report is inserted: both
negative candidate coordinates begin at zero, with their own positive noise. -/
theorem negative_start :
    mindActivity start.val negativeThought=0 ∧
      (∀ b t,mindValue start.val negativeThought b t=0) ∧
      (∀ j,mindRelation start.val negativeThought j=0) := by
  refine ⟨?_,fun _ _ ↦ rfl,?_⟩
  · norm_num [start_activity,startActivity,negativeThought,thought,checkPort,token,negativeWord]
  · intro j
    norm_num [start_relation,enteringRelation,negativeThought,thought]

/-- This is the source's exact zero-link sign test at an explicit
physical point. Finite negative-link retention still needs a path estimate. -/
theorem negative_initial_writer (ε : ℝ) (hε : 0 < ε)
    (u q : Content → ℝ)
    (hqu : u thought=0) (hqq : q thought=0) :
    assembledDrift (mind ε hε).drift u q start.val (.inl (thought,negativeWord)) < 0 := by
  have ha := admission ε hε
  have hg : 0 < currentGain (mind ε hε).drift u start.val := by
    exact currentGain_pos ha _ _
  apply (zero_link_negative_iff _ _ _ _ _ _ hg ?_ (by change (1/2:ℝ)<1; norm_num)
    tested_link_zero).2
  · constructor
    · change 0 < startActivity negativeWord
      norm_num [startActivity,negativeWord,checkPort,thought,token]
    · rw [other_prediction_at_start]
      change (1/2:ℝ)*(1/4)/(1-1/2) <
        3-PageFamily.drive ε (u thought) (q thought) (mindValue start.val thought)
      rw [hqu,hqq,PageFamily.drive_zero_input]
      norm_num
  · exact ha.presence_nonnegative _ (start.property.2 negativeWord)

end
end MindFormal.Logic.L82.NG1
