import MindFormal.Example.CompanionNativeSupport.NativeBankBinding
import MindFormal.Example.CompanionNativeSupport.NativeNoTies
import MindFormal.Example.CompanionNativeSupport.ReferenceQuery
import MindFormal.Tools.CompanionNativeSupport.SymmetricOrders
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue A699Shared A705SupportPrograms
open DeterministicBrownianShift.Joint
open scoped NNReal
attribute [local instance] Classical.propDecidable

def referenceDisagreement (R₀ R₁ : PhysicalGlobalData 6 2 Unit Unit) (race : Bool) : Prop :=
  ¬(referenceReleaseQuery R₀ R₀ race ↔ referenceReleaseQuery R₀ R₁ race)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The original marginal-preserving coupling has exactly half-event
disagreement for both actual inclusive reference-release reads. The same
measurable event bounds all 108 marginal innovations at the original start. -/
theorem native_reference_half (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter)
    (hc : -1 < c.val ∧ c.val < 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ G.μ.real Eᶜ ≤ 567/10^6 ∧
      (∀ ω ∈ E, PairedGood G hG c ω) ∧
      ∀ race, G.μ.real {ω | ω ∈ E ∧ referenceDisagreement
        ((experiment (coupledGround G identicalParameter)
          (coupledGround_completed G hG identicalParameter)).supportHistory ω)
        ((experiment (coupledGround G c)
          (coupledGround_completed G hG c)).supportHistory ω) race} = G.μ.real E/2 := by
  let := G.probability
  let S := sourcePaths (groundBrownian G) horizon
  let T := {ω | pairedTube c (S ω)}
  let R₀ := fun ω ↦ (experiment (coupledGround G identicalParameter)
    (coupledGround_completed G hG identicalParameter)).supportHistory ω
  let R₁ := fun ω ↦ (experiment (coupledGround G c)
    (coupledGround_completed G hG c)).supportHistory ω
  have hmT : MeasurableSet T := (pairedTube_measurable c).preimage
    (sourcePaths_measurable (groundBrownian G) horizon)
  have hb := native_paired_tube_binding G hG c
  have ht₀ := native_time_binding G hG identicalParameter
  have ht₁ := native_time_binding G hG c
  have hn := native_no_ties G hG c hc
  have hp : ∀ᵐ ω ∂G.μ,
      (ω ∈ T ↔ PairedGood G hG c ω) ∧
      (∀ race, firstTime (R₀ ω) race = sourceTime race identicalParameter (S ω) ∧
        firstTime (R₁ ω) race = sourceTime race c (S ω)) ∧
      (PairedGood G hG c ω → ∀ race, firstTime (R₀ ω) race ≠ firstTime (R₁ ω) race) := by
    filter_upwards [hb,ht₀,ht₁,hn] with ω hb ht₀ ht₁ hn
    exact ⟨hb,fun race ↦ ⟨ht₀ race,ht₁ race⟩,hn⟩
  obtain ⟨M,hmM,hzM,hM⟩ := measurable_conull_core _ hp
  let E := T ∩ M
  have hmE : MeasurableSet E := hmT.inter hmM
  have haeM : ∀ᵐ ω ∂G.μ, ω ∈ M := ae_iff.mpr hzM
  have heq : E =ᵐ[G.μ] T := by
    filter_upwards [haeM] with ω hω
    exact propext (and_iff_left hω)
  have hprice : G.μ.real Eᶜ ≤ 567/10^6 := by
    obtain ⟨U,_,hprice,hU⟩ := native_pair_escape
      (coupledGround G identicalParameter) (coupledGround G c)
      (coupledGround_completed G hG identicalParameter) (coupledGround_completed G hG c) rfl
    have hsub : Tᶜ ≤ᵐ[G.μ] Uᶜ := by
      filter_upwards [hb] with ω hb hn hu
      exact hn (hb.mpr (hU ω hu))
    have heqc : Eᶜ =ᵐ[G.μ] Tᶜ := by
      filter_upwards [heq] with ω hω
      exact congrArg Not hω
    rw [measureReal_congr heqc]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans hprice
  refine ⟨E,hmE,hprice,fun ω hω ↦ (hM ω hω.2).1.mp hω.1,fun race ↦ ?_⟩
  have hne : ∀ᵐ ω ∂G.μ, ω ∈ T →
      sourceTime race identicalParameter (S ω) ≠ sourceTime race c (S ω) := by
    filter_upwards [hp] with ω hω ht
    simpa only [← (hω.2.1 race).1,← (hω.2.1 race).2] using hω.2.2 (hω.1.mp ht) race
  have hhalf := symmetric_orders_half T hmT
    (fun ω ↦ sourceTime race identicalParameter (S ω))
    (fun ω ↦ sourceTime race c (S ω))
    ((sourceTime_measurable race identicalParameter).comp (sourcePaths_measurable _ _))
    ((sourceTime_measurable race c).comp (sourcePaths_measurable _ _))
    (source_order_symmetric G c race) hne
  have hquery : {ω | ω ∈ E ∧ referenceDisagreement (R₀ ω) (R₁ ω) race} =
      {ω | ω ∈ E ∧ sourceTime race identicalParameter (S ω) < sourceTime race c (S ω)} := by
    ext ω
    by_cases hω : ω ∈ E
    · have hh := hM ω hω.2
      have hg := hh.1.mp hω.1
      obtain ⟨t,_,_,ht,ht',_⟩ := original_native_events
        (coupledGround G identicalParameter) (coupledGround_completed G hG identicalParameter)
        ω hg.1 (fun s hs d ↦ (hg.2.2 s hs d).1) race
      obtain ⟨s,_,_,hs,hs',_⟩ := original_native_events
        (coupledGround G c) (coupledGround_completed G hG c)
        ω hg.2.1 (fun s hs d ↦ (hg.2.2 s hs d).2) race
      have hts₀ : sourceTime race identicalParameter (S ω) = t :=
        (hh.2.1 race).1.symm.trans (firstTime_of_event _ _ _ ht)
      have hts₁ : sourceTime race c (S ω) = s :=
        (hh.2.1 race).2.symm.trans (firstTime_of_event _ _ _ hs)
      simp only [mem_ofPred_eq,hω,true_and,referenceDisagreement,hts₀,hts₁]
      exact reference_disagreement_iff _ _ race t s ht ht' hs'
    · simp only [mem_ofPred_eq,hω,false_and]
  change G.μ.real {ω | ω ∈ E ∧ referenceDisagreement (R₀ ω) (R₁ ω) race} = _
  rw [hquery]
  have heorder : {ω | ω ∈ E ∧ sourceTime race identicalParameter (S ω) <
      sourceTime race c (S ω)} =ᵐ[G.μ] {ω | ω ∈ T ∧
      sourceTime race identicalParameter (S ω) < sourceTime race c (S ω)} := by
    filter_upwards [heq] with ω hω
    exact congrArg (fun p ↦ p ∧ sourceTime race identicalParameter (S ω) <
      sourceTime race c (S ω)) hω
  rw [measureReal_congr heorder,hhalf,measureReal_congr heq]

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
