import MindFormal.Example.A695LearningValue.FormationWorld
import MindFormal.Example.A695LearningValue.FormationPath

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A continuous extension is used only for choosing a neighborhood.
It equals the original full-pool charge at every physical state. -/
def charge (u : Fin 4 → ℝ) (s : State) (i : Fin 4) : ℝ :=
  max (Concept.drive epsilon (u i) (heldMode (some 3) i) (mindValue s i) +
    epsilon * (max (mindTrace s i ()) 0 / (1+max (mindTrace s i ()) 0)) +
      ∑ j, mindRelation s i j * mindActivity s j) 0

def margin (u : Fin 4 → ℝ) (s : State) (i : Fin 4) : ℝ :=
  charge u s i - (11 / 100) * (1+∑ j, charge u s j)

theorem charge_continuous (u : Fin 4 → ℝ) (i : Fin 4) :
    Continuous (fun s ↦ charge u s i) := by
  have hv : Continuous (fun s : State ↦ mindValue s i) := by
    unfold mindValue
    fun_prop
  have hd : Continuous (fun s : State ↦
      Concept.drive epsilon (u i) (heldMode (some 3) i) (mindValue s i)) :=
    (Concept.drive_local epsilon).continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk hv))
  have hr : Continuous (fun s : State ↦ max (mindTrace s i ()) 0) := by
    unfold mindTrace
    fun_prop
  have hR : Continuous (fun s : State ↦
      max (mindTrace s i ()) 0 / (1 + max (mindTrace s i ()) 0)) :=
    hr.div (continuous_const.add hr) (fun s ↦ by positivity)
  exact ((hd.add (hR.const_mul epsilon)).add
    (continuous_finsetSum _ (fun j _ ↦ by
      unfold mindRelation mindActivity
      fun_prop))).max continuous_const

theorem margin_continuous (u : Fin 4 → ℝ) (i : Fin 4) :
    Continuous (fun s ↦ margin u s i) :=
  (charge_continuous u i).sub ((continuous_const.add
    (continuous_finsetSum _ (fun j _ ↦ charge_continuous u j))).const_mul (11 / 100))

theorem charge_original (u : Fin 4 → ℝ) (s : State) (hs : PhysicalMindState s)
    (i : Fin 4) : assembledInputs drift u (heldMode (some 3)) s i=charge u s i := by
  change max (Concept.drive epsilon (u i) (heldMode (some 3) i) (mindValue s i) +
    Concept.residue epsilon (mindTrace s i) + ∑ j, mindRelation s i j * mindActivity s j) 0 = _
  simp only [charge,Concept.residue,Saturation.ratio,max_eq_left (hs.2 i ())]

def baseCharge (u : Fin 4 → ℝ) (s : State) (i : Fin 4) : ℝ :=
  u i + ∑ j, mindRelation s i j * mindActivity s j

theorem reference_charge_bounds (pass : Bool) {t : ℝ} (ht : 0 ≤ t) (i : Fin 4) :
    baseCharge (input t) (state pass t) i ≤ charge (input t) (state pass t) i ∧
      charge (input t) (state pass t) i ≤ baseCharge (input t) (state pass t) i + 3*epsilon := by
  have hu := input_bounds t i
  have hq : heldMode (some 3) i ∈ ({0,1} : Set ℝ) := by
    unfold heldMode
    split_ifs <;> simp
  have hd := Concept.drive_bounds (by norm_num [epsilon] : 0 ≤ epsilon) hu.1 hq
    (mindValue (state pass t) i)
  have hr := Saturation.ratio_bounds ((state_physical pass ht).2 i ())
  have hsum : 0 ≤ ∑ j, mindRelation (state pass t) i j * mindActivity (state pass t) j := by
    apply Finset.sum_nonneg
    intro j hj
    have hw : 0 ≤ mindRelation (state pass t) i j := by
      change 0 ≤ (if pass then link i j else 0)*Real.smoothTransition t
      cases pass <;> simp only [Bool.false_eq_true,ite_false,ite_true,zero_mul]
      · exact le_rfl
      · exact mul_nonneg (link_bounds i j).1 (Real.smoothTransition.nonneg t)
    exact mul_nonneg hw (activity_bounds t j).1
  have he : 0 ≤ epsilon := by norm_num [epsilon]
  have hR : 0 ≤ epsilon*Saturation.ratio (mindTrace (state pass t) i ()) ∧
      epsilon*Saturation.ratio (mindTrace (state pass t) i ()) ≤ epsilon :=
    ⟨mul_nonneg he hr.1,(mul_le_mul_of_nonneg_left hr.2.le he).trans_eq (mul_one _)⟩
  have hdiff : Concept.drive epsilon (input t i) (heldMode (some 3) i)
      (mindValue (state pass t) i) ≤ input t i+2*epsilon := by
    norm_num only [epsilon] at hd ⊢
    nlinarith [hu.2]
  have hraw : 0 ≤ Concept.drive epsilon (input t i) (heldMode (some 3) i)
      (mindValue (state pass t) i)+Concept.residue epsilon (mindTrace (state pass t) i)+
        ∑ j, mindRelation (state pass t) i j*mindActivity (state pass t) j := by
    change 0 ≤ _+epsilon*Saturation.ratio _+_
    linarith [hu.1,hd.1,hR.1]
  unfold charge
  rw [max_eq_left ((state_physical pass ht).2 i ())]
  change 0 ≤ _ + epsilon * Saturation.ratio _ + _ at hraw
  simp only [Saturation.ratio] at hraw hR
  rw [max_eq_left hraw]
  dsimp only [baseCharge]
  constructor <;> linarith [hd.1,hR.1,hR.2]

end
end MindFormal.A695LearningValue.Formation
