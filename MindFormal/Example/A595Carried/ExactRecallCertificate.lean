import MindFormal.Example.A595Carried.ExactRecallProbability

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.ExactRecall
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (high : Bool)

structure CertifiedPath (z : Ω) : Prop where
  original : ∀ t : ℝ≥0,t≤ horizon → ∀ c : Coord,
    ((experiment B hB high).supportHistory z).driver t c=
      ∑ j,PageFamily.matrix noise c j*B.brownian j t z
  state : ∀ t∈Icc (0:ℝ) horizon,
    ‖((experiment B hB high).supportHistory z).state t-(nativeReference high).state t‖≤
      stateError allowance
  input : ∀ t∈Ioc (0:ℝ) horizon,
    ((experiment B hB high).supportHistory z).input t=after
  pulse : ∀ t∈Icc (0:ℝ) horizon,
    ((experiment B hB high).supportHistory z).pulse t=focus
  clocks : ∀ c k,
    (((((experiment B hB high).supportHistory z).native horizon c).search k).event)=
      if k=0 then some (0,2) else none
  read : (high=true → z∈recallEvent B hB high) ∧
    (high=false → z∉recallEvent B hB high)

theorem recall_certificate : ∃ good : Set Ω,MeasurableSet good ∧
    1-failure≤ B.μ.real good ∧ ∀ z∈good,CertifiedPath B hB high z := by
  let := B.probability
  have hp : ∀ᵐ z ∂B.μ,z∉bad B hB high → z∈(univ:Set Ω) → CertifiedPath B hB high z := by
    filter_upwards [noise_window B hB high,read_window B hB high,
      physicalBrownian_good_ae (experiment B hB high).own.data.toPhysicalNoiseData,
      (experiment B hB high).ownPath_constant (constantNoise noise)] with z hn hr hg hor hb _
    refine ⟨?_,?_,fun _ ht ↦ actual_return B hB high z hg ht,
      fun _ ht ↦ actual_pulse B hB high z ht,?_,hr hb⟩
    · intro t ht c
      rw [(experiment B hB high).own_driver_eq hg,hor t (by
        simpa [experiment,episodeExperiment,EpisodeCalendar.boundary] using ht)]
      rfl
    · intro t ht
      have h := actual_corridor B hB high z hg (hn hb) ⟨t,ht⟩
      rw [native_reference_eq high ht]
      have he : referencePath high t=(reference high).path ⟨t,ht⟩ :=
        Set.IccExtend_val horizon.coe_nonneg (reference high).path ⟨t,ht⟩
      rw [he]
      exact h
    · exact event_complete high _ (actual_initial B hB high z)
        (actual_reads B hB high z) (actual_pause B hB high z)
  obtain ⟨good,hm,hp,hg⟩ := Page.certified_event B.μ (bad B hB high) univ
    (CertifiedPath B hB high) (ε:=0) (noise_price B hB high) (by simp) hp
  exact ⟨good,hm,by simpa using hp,hg⟩

end
end MindFormal.A595Carried.ExactRecall
