import MindFormal.Example.A695LearningValue.PriceGeometry

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set Filter
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def score (information : Bool) (u : Fin 7 → ℝ) (s : State) (i : Fin 7) : ℝ :=
  assembledInputs (drift information) u (heldMode none) s i /
    pool (drift information).activity.σ
      (assembledInputs (drift information) u (heldMode none) s) -
        (drift information).activity.g

def winner (information priced : Bool) (view : Fin 2) : Option (Fin 3) :=
  if information then (if priced ∧ view=0 then some 2 else none)
  else if priced then some 2 else some (view.castLE (by omega))

def withTrace (s : State) (r : Fin 7 → ℝ) : State
  | .inr (.inr (.inr (i,_))) => r i
  | c => s c

theorem transformed_continuous (information : Bool) (u : Fin 7 → ℝ) (i : Fin 7) :
    Continuous (fun s : State ↦ assembledInputs (drift information) u (heldMode none) s i) := by
  have hv : Continuous (fun s : State ↦ (u i,(0 : ℝ),mindValue s i)) := by
    unfold mindValue
    fun_prop
  have he := (drive_local epsilon).continuous.comp hv
  have hp : Continuous (fun s : State ↦ ∑ j : Fin 7,
      mindRelation s i j * mindActivity s j) := by
    unfold mindRelation mindActivity
    fun_prop
  have hh := (he.add hp).max (continuous_const (y := (0 : ℝ)))
  convert hh using 1
  funext s
  cases information <;> simp [assembledInputs,rawInput,heldMode,drift,
    canonicalPresenceData,EquationInstance.drift,mind,withDrive,RationalMind.toInstance,
    data,informationData,positivePartTransform,oneContentDriftData]

theorem score_continuous (information : Bool) (u : Fin 7 → ℝ) (i : Fin 7) :
    Continuous (fun s : State ↦ score information u s i) := by
  apply (Continuous.div (transformed_continuous information u i) ?_ ?_).sub continuous_const
  · exact continuous_const.add
      (continuous_finsetSum _ fun j _ ↦ transformed_continuous information u j)
  · intro s
    exact (pool_pos _ _ (drift information).activity.σ_pos
      (fun _ ↦ (drift information).transform.nonneg _)).ne'

theorem target_score (information : Bool) (u : Fin 7 → ℝ) (s : State) (i : Fin 7) :
    target information u s i = max (score information u s i) 0 := rfl

/-- Strict unclipped margins, including every rival. The arbitrary trace
bank is harmless because residue is zero; no trace is reset in a run. -/
theorem reference_scores (information priced : Bool) (view : Fin 2) (r : Fin 7 → ℝ)
    (i : Fin 3) :
    if winner information priced view=some i then
      1/2000 < score information (queryInput information priced view)
        (withTrace (center information priced view) r) (concept i)
    else score information (queryInput information priced view)
      (withTrace (center information priced view) r) (concept i) < 0 := by
  cases information <;> cases priced <;> fin_cases view <;> fin_cases i
  all_goals norm_num [score,queryInput,center,limitingRow,activeContent,groupSize,
    PriceRows.equilibrium,queryActivity,f,fine,hub,concept,winner,heldMode,drift,
    canonicalPresenceData,EquationInstance.drift,mind,withDrive,RationalMind.toInstance,
    data,informationData,assembledInputs,rawInput,withTrace,mindActivity,mindRelation,
    mindTrace,mindValue,drive,Concept.valueMass,Saturation.magnitude,Saturation.ratio,
    pool,positivePartTransform,oneContentDriftData,Fin.sum_univ_succ]

/-- A single open complete-state margin box preserves both the winner
target and exact clipping of all rivals. It also supplies the protected
control for any complete price perturbation remaining in this box. -/
theorem margin_box (information priced : Bool) (view : Fin 2) (r : Fin 7 → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : State,
      ‖s-withTrace (center information priced view) r‖ < C → ∀ i : Fin 3,
      if winner information priced view=some i then
        1/4000 < target information (queryInput information priced view) s (concept i)
      else target information (queryInput information priced view) s (concept i)=0 := by
  let z := withTrace (center information priced view) r
  let V : Set State := {s | ∀ i : Fin 3,
    if winner information priced view=some i then
      (1/4000 : ℝ) < score information (queryInput information priced view) s (concept i)
    else score information (queryInput information priced view) s (concept i)<0}
  have hV : IsOpen V := by
    simp only [V, ofPred_forall]
    change IsOpen (⋂ i : Fin 3, {s : State | if winner information priced view=some i then
      (1/4000 : ℝ) < score information (queryInput information priced view) s (concept i)
      else score information (queryInput information priced view) s (concept i)<0})
    apply isOpen_iInter_of_finite
    intro i
    split_ifs
    · exact isOpen_lt continuous_const (score_continuous _ _ _)
    · exact isOpen_lt (score_continuous _ _ _) continuous_const
  have hz : z ∈ V := by
    intro i
    have hs := reference_scores information priced view r i
    split_ifs at hs ⊢ <;> linarith
  obtain ⟨C,hC,hsub⟩ := Metric.isOpen_iff.mp hV z hz
  refine ⟨C,hC,fun s hs i ↦ ?_⟩
  have hh := hsub (by simpa only [Metric.mem_ball,dist_eq_norm] using hs) i
  rw [target_score]
  split_ifs at hh ⊢
  · exact hh.trans_le (le_max_left _ _)
  · exact max_eq_right hh.le

end
end MindFormal.A695LearningValue.Price
