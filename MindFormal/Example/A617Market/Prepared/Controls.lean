import MindFormal.Example.A617Market.Prepared.Welfare

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}

theorem approval_measurable (hε : 0 < ε) (c : Control)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) :
    Measurable (fun ω ↦ Acquired.approval (controlState hε c G hG ω 10)) := by
  let E := controlExperiment hε c G hG
  have hm := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 (10:ℝ≥0)
  have hs : Measurable (fun ω ↦ controlState hε c G hG ω 10) := by
    convert (measurable_subtype_coe.comp hm).mono (G.filtration.le 10) le_rfl using 1
    funext ω
    simp [controlState,PhysicalGlobalData.state,PhysicalGlobalData.realPath,E]
  exact (((measurable_pi_apply _).comp hs).sub ((measurable_pi_apply _).comp hs)).sub
    (((measurable_pi_apply _).comp hs).sub ((measurable_pi_apply _).comp hs))

def approvalSet {N : ℕ} (hε : 0 < ε) (c : Control)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) : Set Ω :=
  {ω | ∀ i : Fin N,0 < Acquired.approval (controlState hε c (personGround G i) hG ω 10)}

theorem approvalSet_measurable {N : ℕ} (hε : 0 < ε) (c : Control)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    MeasurableSet (approvalSet hε c G hG) := by
  simpa only [approvalSet,Set.ofPred_forall] using
    (MeasurableSet.iInter fun i : Fin N ↦ measurableSet_lt measurable_const
      (approval_measurable hε c (personGround G i) hG))

/-- Fresh fair selection of one of two entire receipt experiments. Its
conditional branch probabilities are the actual native comparison events;
the draw may be shared by the whole population. -/
def fairApprovalProbability {N : ℕ} (hε : 0 < ε) (lo hi : Control)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) : ℝ :=
  (G.μ.real (approvalSet hε lo G hG)+G.μ.real (approvalSet hε hi G hG))/2

theorem matched_reward_variance :
    (controlReward 3+controlReward 4)/2=controlReward 1 ∧
    0 < ((controlReward 3-controlReward 1)^2+(controlReward 4-controlReward 1)^2)/2 ∧
    (controlReward 5+controlReward 0)/2=controlReward 2 ∧
    0 < ((controlReward 5-controlReward 2)^2+(controlReward 0-controlReward 2)^2)/2 := by
  norm_num [controlReward]

/-- Both controls share Q0.5's event and exact original-noise bill.
Negative comparison is used only as disapproval, never as a V winner. -/
theorem variability_controls {N : ℕ} (hN : 2 ≤ N) (hε : 0 < ε)
    (hε1 : ε ≤ 1/1000000000000)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    let δ := 56*N*Real.exp (-(noiseRadius^2/(20*ε^2)))
    G.μ.real (approvalSet hε 1 G hG) ≤ δ ∧
    |fairApprovalProbability hε 3 4 G hG-1/2| ≤ δ ∧
    1-δ ≤ G.μ.real (approvalSet hε 2 G hG) ∧
    |fairApprovalProbability hε 5 0 G hG-1/2| ≤ δ := by
  let := G.probability
  let δ := 56*N*Real.exp (-(noiseRadius^2/(20*ε^2)))
  obtain ⟨good,hm,hp,ht⟩ := population_controls hε hε1 G hG
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hcompl : G.μ.real goodᶜ ≤ δ := by
    rw [probReal_compl_eq_one_sub hm]
    linarith
  have hpos (c : Control) (hc : c=0 ∨ c=2 ∨ c=4) :
      1-δ ≤ G.μ.real (approvalSet hε c G hG) := by
    apply hp.trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω i
    have hs := ControlTube.control_signs hε1 (ht ω hω i)
    rcases hc with rfl | rfl | rfl
    · exact lt_trans (by norm_num) ((ht ω hω i 0).prepared_approval hε1)
    · exact hs.2.1
    · exact hs.2.2.2.1
  have hneg (c : Control) (hc : c=1 ∨ c=3 ∨ c=5) :
      G.μ.real (approvalSet hε c G hG) ≤ δ := by
    apply le_trans (measureReal_mono (show approvalSet hε c G hG ⊆ goodᶜ from ?_)) hcompl
    intro ω hω hg
    let i : Fin N := ⟨0,by omega⟩
    have hs := ControlTube.control_signs hε1 (ht ω hg i)
    have hi := hω i
    rcases hc with rfl | rfl | rfl
    · linarith [hs.1]
    · linarith [hs.2.2.1]
    · linarith [hs.2.2.2.2]
  have hb (c : Control) : 0 ≤ G.μ.real (approvalSet hε c G hG) ∧
      G.μ.real (approvalSet hε c G hG) ≤ 1 := by
    refine ⟨measureReal_nonneg,?_⟩
    simpa only [probReal_univ] using
      (measureReal_mono (μ:=G.μ) (subset_univ (approvalSet hε c G hG)))
  have hmixed (lo hi : Control) (hl : G.μ.real (approvalSet hε lo G hG) ≤ δ)
      (hh : 1-δ ≤ G.μ.real (approvalSet hε hi G hG)) :
      |fairApprovalProbability hε lo hi G hG-1/2| ≤ δ := by
    dsimp only [fairApprovalProbability]
    exact abs_le.mpr ⟨by linarith [(hb lo).1],by linarith [(hb hi).2]⟩
  exact ⟨hneg 1 (Or.inl rfl),hmixed 3 4 (hneg 3 (Or.inr (Or.inl rfl)))
    (hpos 4 (Or.inr (Or.inr rfl))),hpos 2 (Or.inr (Or.inl rfl)),
    hmixed 5 0 (hneg 5 (Or.inr (Or.inr rfl))) (hpos 0 (Or.inl rfl))⟩

end
end MindFormal.A617Market.Prepared
