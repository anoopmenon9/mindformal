import MindFormal.Example.CompanionNativeSupport.NativeFirstHit
import MindFormal.Example.CompanionNativeSupport.PairRemoval
import MindFormal.Example.CompanionNativeSupport.AuxiliaryNoTies
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue A773ChangeOfMeasure A699Shared
open AccessibleOutcome A705SupportPrograms DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On the original certified paired tube the actual first native event
times differ almost surely in each race. The auxiliary law is transferred
through one equivalent measure, with both native paths identified. -/
theorem native_no_ties (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter)
    (hc : -1 < c.val ∧ c.val < 1) :
    ∀ᵐ ω ∂G.μ, PairedGood G hG c ω → ∀ race,
      firstTime ((experiment (coupledGround G identicalParameter)
        (coupledGround_completed G hG identicalParameter)).supportHistory ω) race ≠
      firstTime ((experiment (coupledGround G c)
        (coupledGround_completed G hG c)).supportHistory ω) race := by
  let := G.probability
  obtain ⟨Q,hQ,he,W,hm,hl,hr⟩ := pair_native_removal G hG c hc
  have hnull (race : Bool) : Q {ω | auxHit race identicalParameter (W ω) =
      auxHit race c (W ω) ∧ auxHit race identicalParameter (W ω) ≤ horizon} = 0 := by
    have hA : MeasurableSet {w | auxHit race identicalParameter w = auxHit race c w ∧
        auxHit race identicalParameter w ≤ horizon} :=
      (measurableSet_eq_fun (auxHit_measurable race identicalParameter)
        (auxHit_measurable race c)).inter
          (measurableSet_le (auxHit_measurable race identicalParameter) measurable_const)
    exact (hl.measure_mem_eq hA).trans (auxiliary_no_ties G c hc race)
  have hn (race : Bool) : ∀ᵐ ω ∂G.μ, ¬(auxHit race identicalParameter (W ω) =
      auxHit race c (W ω) ∧ auxHit race identicalParameter (W ω) ≤ horizon) := by
    have ha : ∀ᵐ ω ∂Q, ¬(auxHit race identicalParameter (W ω) =
        auxHit race c (W ω) ∧ auxHit race identicalParameter (W ω) ≤ horizon) := by
      apply ae_iff.mpr
      simpa only [not_not] using hnull race
    exact he.2.ae_le ha
  filter_upwards [hr,ae_all_iff.mpr hn] with ω hr hn hg race heq
  obtain ⟨t,ht,htH,ht0,_,_⟩ := original_native_events
    (coupledGround G identicalParameter) (coupledGround_completed G hG identicalParameter)
    ω hg.1 (fun s hs d ↦ (hg.2.2 s hs d).1) race
  obtain ⟨s,hs,_,hs0,_,_⟩ := original_native_events
    (coupledGround G c) (coupledGround_completed G hG c)
    ω hg.2.1 (fun s hs d ↦ (hg.2.2 s hs d).2) race
  have hts : t = s := by
    rw [firstTime_of_event _ _ _ ht0,firstTime_of_event _ _ _ hs0] at heq
    exact heq
  have h0 := removal_first_hit (coupledGround G identicalParameter)
    (coupledGround_completed G hG identicalParameter) ω race t ht0 _ (hr hg).1.2
  have h1 := removal_first_hit (coupledGround G c)
    (coupledGround_completed G hG c) ω race s hs0 _ (hr hg).2.2
  apply hn race
  constructor
  · change compactFirstHit _ _ _ = compactFirstHit _ _ _
    rw [h0,h1,hts]
  · change compactFirstHit _ _ _ ≤ _
    rw [h0]
    exact_mod_cast (show t.toNNReal ≤ horizon by
      rw [Real.toNNReal_le_iff_le_coe]
      exact htH.trans (by norm_num [horizon]))

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
