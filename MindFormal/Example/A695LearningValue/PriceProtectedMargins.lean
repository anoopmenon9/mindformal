import MindFormal.Example.A695LearningValue.PriceMargins

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set Filter
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem transformed_joint_continuous (information : Bool) (i : Fin 7) :
    Continuous (fun p : (Fin 7 → ℝ) × State ↦
      assembledInputs (drift information) p.1 (heldMode none) p.2 i) := by
  have hv : Continuous (fun p : (Fin 7 → ℝ) × State ↦ (p.1 i,(0:ℝ),mindValue p.2 i)) := by
    unfold mindValue
    fun_prop
  have he := (drive_local epsilon).continuous.comp hv
  have hp : Continuous (fun p : (Fin 7 → ℝ) × State ↦
      ∑ j : Fin 7, mindRelation p.2 i j*mindActivity p.2 j) := by
    unfold mindRelation mindActivity
    fun_prop
  have hh := (he.add hp).max (continuous_const (y := (0:ℝ)))
  convert hh using 1
  funext p
  cases information <;> simp [assembledInputs,rawInput,heldMode,drift,
    canonicalPresenceData,EquationInstance.drift,mind,withDrive,RationalMind.toInstance,
    data,informationData,positivePartTransform,oneContentDriftData]

theorem score_joint_continuous (information : Bool) (i : Fin 7) :
    Continuous (fun p : (Fin 7 → ℝ) × State ↦ score information p.1 p.2 i) := by
  apply (Continuous.div (transformed_joint_continuous information i) ?_ ?_).sub continuous_const
  · exact continuous_const.add
      (continuous_finsetSum _ fun j _ ↦ transformed_joint_continuous information j)
  · intro p
    exact (pool_pos _ _ (drift information).activity.σ_pos
      (fun _ ↦ (drift information).transform.nonneg _)).ne'

/-- A nonzero open budget for the complete price perturbation, including
its input, learned links, value gain, full pool and carried traces.
It preserves existing distinct fine reference labels and their target
margins. It claims no equality of noisy distinction probabilities. -/
theorem protected_margin (view : Fin 2) (r : Fin 7 → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u z,
      ‖u-queryInput false false view‖ < C →
      ‖z-withTrace (center false false view) r‖ < C → ∀ i : Fin 3,
      if winner false false view=some i then
        1/4000 < target false u z (concept i)
      else target false u z (concept i)=0 := by
  let z := withTrace (center false false view) r
  let V : Set ((Fin 7 → ℝ) × State) := {p | ∀ i : Fin 3,
    if winner false false view=some i then
      (1/4000:ℝ) < score false p.1 p.2 (concept i)
    else score false p.1 p.2 (concept i) < 0}
  have hV : IsOpen V := by
    simp only [V,ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    split_ifs
    · exact isOpen_lt continuous_const (score_joint_continuous false _)
    · exact isOpen_lt (score_joint_continuous false _) continuous_const
  have hz : (queryInput false false view,z) ∈ V := by
    intro i
    have hh := reference_scores false false view r i
    split_ifs at hh ⊢ <;> linarith
  obtain ⟨C,hC,hsub⟩ := Metric.isOpen_iff.mp hV _ hz
  refine ⟨C,hC,?_⟩
  intro u s hu hs i
  have hd : dist (u,s) (queryInput false false view,z) < C := by
    rw [Prod.dist_eq,max_lt_iff]
    simpa only [dist_eq_norm] using And.intro hu hs
  have hh := hsub hd i
  rw [target_score]
  split_ifs at hh ⊢
  · exact hh.trans_le (le_max_left _ _)
  · exact max_eq_right hh.le

end
end MindFormal.A695LearningValue.Price
