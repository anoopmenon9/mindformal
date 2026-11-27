import MindFormal.Example.A595Carried.ActiveProbability
import MindFormal.Run.A595Carried.PreActCriterion

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem fixed_unique (w : C(HorizonTime (horizon:ℝ),State))
    (hw : w ⟨0,le_rfl,horizon.coe_nonneg⟩=0)
    (hwt : ∀ t i l,mindTrace (w t) i l=0)
    (x y : C(HorizonTime (horizon:ℝ),State))
    (hx : PhysicalFixedSolution horizon.coe_nonneg (mind 1 0).drift
      (fun _ ↦ before) (fun _ ↦ focus) initial.val w x)
    (hy : PhysicalFixedSolution horizon.coe_nonneg (mind 1 0).drift
      (fun _ ↦ before) (fun _ ↦ focus) initial.val w y) : x=y := by
  have hu := physicalDrift_nonexplosion (mind 1 0).drift regular
    (fun l ↦ by rw [rate_eq]; norm_num) horizon.coe_nonneg (U:=2) (by norm_num)
    (fun _ ↦ before) (fun _ ↦ focus) measurable_const measurable_const
    (fun _ _ ↦ by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mpr
      intro i; fin_cases i <;> norm_num [before])
    (fun _ _ i ↦ by fin_cases i <;> norm_num [before])
    (fun _ _ i ↦ by fin_cases i <;> norm_num [focus])
    initial.val initial.property w hw hwt
  exact hu.unique hx hy

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0<ε)

/-- Constant loading identifies the two original drivers on the same
supplied Brownian family. This is derived separately for each pair of
thresholds; no uncountable intersection is taken. -/
theorem driver_agreement (a b : ℝ) : ∀ᵐ z ∂B.μ,
    (((experiment B hB ε a hε).supportHistory z).toFinite horizon).driver=
      (((experiment B hB ε b hε).supportHistory z).toFinite horizon).driver := by
  let Ea := experiment B hB ε a hε
  let Eb := experiment B hB ε b hε
  filter_upwards [Ea.ownPath_constant (constantNoise ε a),Eb.ownPath_constant (constantNoise ε b),
    physicalBrownian_good_ae Ea.own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae Eb.own.data.toPhysicalNoiseData] with z ha hb hga hgb
  apply ContinuousMap.ext
  intro t
  funext c
  have ht : (t:ℝ)∈Icc 0 (horizon:ℝ) := t.property
  change (Ea.own.data.toPhysicalNoiseData.globalData z).driver ⟨(t:ℝ),ht.1⟩ c=
    (Eb.own.data.toPhysicalNoiseData.globalData z).driver ⟨(t:ℝ),ht.1⟩ c
  have hta : (⟨(t:ℝ),ht.1⟩:ℝ≥0)≤Ea.horizon := by
    change (t:ℝ)≤(Ea.horizon:ℝ)
    simpa [Ea,experiment,episodeExperiment,calendar,EpisodeCalendar.boundary] using ht.2
  have htb : (⟨(t:ℝ),ht.1⟩:ℝ≥0)≤Eb.horizon := by
    change (t:ℝ)≤(Eb.horizon:ℝ)
    simpa [Eb,experiment,episodeExperiment,calendar,EpisodeCalendar.boundary] using ht.2
  exact (Ea.own_driver_eq hga _ c).trans ((ha _ hta c).trans
    ((show loadedSum ((constantNoise ε a).matrix c) Ea.ground.brownian ⟨(t:ℝ),ht.1⟩ z=
      loadedSum ((constantNoise ε b).matrix c) Eb.ground.brownian ⟨(t:ℝ),ht.1⟩ z from rfl).trans
      ((hb _ htb c).symm.trans (Eb.own_driver_eq hgb _ c).symm)))

theorem response_agreement (a b : ℝ) : ∀ᵐ z ∂B.μ,
    response B hB hε a z=response B hB hε b z := by
  filter_upwards [driver_agreement B hB hε a b,
    physicalBrownian_good_ae (experiment B hB ε a hε).own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae (experiment B hB ε b hε).own.data.toPhysicalNoiseData]
    with z hd ha hb
  have hx := response_equation B hB hε a z ha
  have hy := response_equation B hB hε b z hb
  rw [hd] at hx
  apply fixed_unique _ (((experiment B hB ε b hε).supportHistory z).toFinite horizon).driver_zero
    (((experiment B hB ε b hε).supportHistory z).toFinite horizon).driver_trace _ _ hx hy

/-- Exact native event characterization on the solved auxiliary response.
There is no assertion about the post-act state, which continues with its
causal returned input. -/
theorem native_hit_iff (ω : ℝ) (z : Ω) :
    z∈actEvent B hB hε ω ↔
      ∃ t : HorizonTime (horizon:ℝ),ω≤ scoreMap (response B hB hε ω z t) := by
  let G := (experiment B hB ε ω hε).supportHistory z
  let D := G.toFinite horizon
  have hfocus : ((D.flow.schedule D.coupledHistory true).search 0).event=some (0,2) := by
    change G.finiteEvent horizon true 0=some (0,2)
    rw [← physicalGlobal_native_event]
    exact initial_focus B hB hε ω z horizon horizon.coe_nonneg
  have hp : (horizon:ℝ)≤D.flow.pause true := by
    change (horizon:ℝ)≤(mind ε ω).pause true
    norm_num [horizon,mind,Source.withDrive,Source.withGain,Source.withAttention,
      data,Nonidentification.data,RationalMind.toInstance]
  have hc := preAct_hit_iff D.flow D.coupledHistory (physical_coupled_history_spec D)
    2 1 hfocus hp (fun s ↦ scoreMap s.val) ω (action_guard_eq ε ω) (off_action ε ω)
  constructor
  · intro ha
    obtain ⟨k,t,_,he⟩ := (ConditionalRoutes.answerEvent_iff_native _ _ _ _ _ z).mp ha
    have hfinite : ((D.flow.schedule D.coupledHistory false).search k).event=some (t,1) := by
      rwa [physicalGlobal_native_event] at he
    obtain ⟨s,hs,hscore⟩ := hc.mp ⟨k,t,hfinite⟩
    rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem horizon.coe_nonneg _ hs] at hscore
    exact ⟨⟨s,hs⟩,hscore⟩
  · rintro ⟨t,ht⟩
    have haux : ∃ s∈Icc 0 (horizon:ℝ),ω≤ scoreMap
        ((D.flow.path (preActClocks 2)).IccExtend horizon.coe_nonneg s).val := by
      refine ⟨t,t.property,?_⟩
      rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem horizon.coe_nonneg _ t.property]
      exact ht
    obtain ⟨k,s,he⟩ := hc.mpr haux
    have hglobal : ((G.native horizon false).search k).event=some (s,1) := by
      rw [physicalGlobal_native_event]
      exact he
    have hat := ((G.native horizon false).search k).attained s 1 hglobal
    have hs0 : 0 ≤ s :=
      (mul_nonneg (Nat.cast_nonneg k) (G.pause_pos false).le).trans
        (native_event_time_lower (G.native horizon false) k s 1 hglobal)
    exact (ConditionalRoutes.answerEvent_iff_native _ _ _ _ _ z).mpr
      ⟨k,s,⟨hs0,hat.2.1⟩,hglobal⟩

/-- Raising the threshold can only remove a first act. The proof couples
the original drivers and derives the shared pre-act response, retaining all
subsequent feedback differences. -/
theorem act_monotone {a b : ℝ} (hab : a≤b) :
    actEvent B hB hε b ≤ᵐ[B.μ] actEvent B hB hε a := by
  filter_upwards [response_agreement B hB hε a b] with z hz hb
  obtain ⟨t,ht⟩ := (native_hit_iff B hB hε b z).mp hb
  apply (native_hit_iff B hB hε a z).mpr
  refine ⟨t,?_⟩
  rw [hz]
  exact hab.trans ht

theorem probability_antitone : Antitone (probability B hB) := by
  intro a b hab
  let := B.probability
  exact ENNReal.toReal_mono (by finiteness)
    (measure_mono_ae (act_monotone B hB (show 0<noise by norm_num [noise]) hab))

theorem probability_integrable (lo hi : ℝ) :
    IntervalIntegrable (probability B hB) volume lo hi := by
  exact (probability_antitone B hB).intervalIntegrable

end
end MindFormal.A595Carried.Active
