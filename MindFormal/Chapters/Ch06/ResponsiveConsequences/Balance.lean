import MindFormal.Chapters.Ch06.ResponsiveConsequences.Continuation
import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Chapters.Ch11.InformationOwn
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- SR14's exact complete writer balance. Positivity of gain and each value
rate is supplied by admission; neither presence nor activity is divided out,
and a response zero is not replaced by zero prediction error. -/
theorem writer_balance (E : StateExperiment Ω N n T Λ J)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    assembledDrift E.mind.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget E.mind.activity.σ E.mind.activity.g
        (assembledInputs E.mind.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, structuralBracket E.mind.drift u q s i j = 0) ∧
      (∀ i b a, E.mind.presence (mindTrace s i) * E.mind.response
        (fun b' ↦ E.mind.drift.reward u b' -
          ∑ j, E.mind.presence (mindTrace s j) / E.mind.τ a * mindValue s j b' a) b = 0) :=
  drift_zero_iff E.admission u q s

/-- Under the named constant-state comparison, every ongoing mode has zero
full drift almost everywhere. The reference has its own native IV/V clocks
and strict-past D10 world; a separate indifferent-world hold is not inferred.
Together with writer_balance this is the necessary and sufficient local
equation test, conditional on that native input/mode compatibility. -/
theorem constant_native_balance (E : StateExperiment Ω N n T Λ J)
    (G : PhysicalGlobalData N n T Λ) (coefficients : G.data = E.mind.drift)
    (zero : G.driver = 0) (H : ℝ≥0) (s : MindState (Fin N) n T Λ)
    (h_state : ∀ t ∈ Icc (0 : ℝ) H, G.state t = s) :
    (∀ᵐ t, t ∈ Ioo (0 : ℝ) H →
      assembledDrift E.mind.drift (G.input t) (G.pulse t) s = 0) ∧
    (∀ u q, type_of% (writer_balance E u q s)) := by
  let R := ResponsivePerturbation.reference G zero H
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      R.path.IccExtend H.property t = s :=
    (ResponsivePerturbation.reference_state G zero H t ht).trans (h_state t ht)
  refine ⟨?_,fun u q ↦ writer_balance E u q s⟩
  filter_upwards [learningReference_ae_deriv R] with t hd ht
  have hfix : ∀ᶠ z in 𝓝 t, R.path.IccExtend H.property z = s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
    exact hs z ⟨hz.1.le,hz.2.le⟩
  have hm := ResponsivePerturbation.reference_input_mode G zero H t ⟨ht.1.le,ht.2.le⟩
  have hc : assembledDrift G.data (G.input t) (G.pulse t) s = 0 := by
    funext j
    have hconst : HasDerivAt (fun z ↦ R.path.IccExtend H.property z j) 0 t :=
      (hasDerivAt_const t (s j)).congr_of_eventuallyEq
        (hfix.mono fun z hz ↦ congrFun hz j)
    have hh := (hd ht j).unique hconst
    change assembledDrift G.data (R.input t) (R.mode t)
      (R.path.IccExtend H.property t) j = 0 at hh
    rw [hs t ⟨ht.1.le,ht.2.le⟩,hm.1,hm.2] at hh
    exact hh
  simpa only [coefficients] using hc

/-- SR14 sufficiency on a native zero-driver continuation: zero complete
drift at the proposed physical state, along that continuation's own returned
input and mode, makes the constant physical path its fixed-history solution.
Native histories are retained and uniqueness identifies the original state.
This is an equation statement, not an invariant noisy law. -/
theorem native_constant_of_balance (G : PhysicalGlobalData N n T Λ)
    (zero : G.driver=0) (H : ℝ≥0) (s : MindState (Fin N) n T Λ)
    (physical : PhysicalMindState s) (start : G.start.val=s)
    (balance : ∀ᵐ t, t ∈ Ioo (0:ℝ) H →
      assembledDrift G.data (G.input t) (G.pulse t) s=0) :
    ∀ t ∈ Icc (0:ℝ) H, G.state t=s := by
  let D := G.toFinite H
  let Q := D.coupledHistory
  let x : C(HorizonTime (H : ℝ), PhysicalState N n T Λ) :=
    ContinuousMap.const _ ⟨s,physical⟩
  let f := fun t ↦ assembledDrift D.data (D.world.input (Q false).val t)
    (historyPulse (D.pause true) (Q true).val t) s
  have hne (a : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := by
    rw [ae_iff]
    simp
  have fzero : ∀ᵐ t, t ∈ Icc (0:ℝ) H → f t=0 := by
    filter_upwards [balance,hne (0:ℝ),hne (H:ℝ)] with t ht h0 hH hmem
    have hm := ht ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0),lt_of_le_of_ne hmem.2 hH⟩
    dsimp only [f]
    rw [← physicalGlobal_input_eq G H t hmem]
    have hp := funext (physicalGlobal_pulse_eq G H t hmem)
    change assembledDrift G.data (G.input t)
      (historyPulse (G.pause true) ((G.toFinite H).coupledHistory true).val t) s=0
    rw [← hp]
    exact hm
  have hi : IntervalIntegrable f volume 0 H := by
    apply (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ ↦ (0 : MindState (Fin N) n T Λ)) volume 0 H).congr_ae
    filter_upwards [ae_restrict_of_ae fzero,
      ae_restrict_mem measurableSet_uIoc] with t ht hmem
    exact (ht (by simpa only [uIcc_of_le H.coe_nonneg] using uIoc_subset_uIcc hmem)).symm
  have hint (t : HorizonTime (H : ℝ)) : (∫ z in (0:ℝ)..(t:ℝ), f z)=0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [fzero] with z hz hmem
    have hz' : z ∈ Icc (0:ℝ) H := by
      have hh := uIoc_subset_uIcc hmem
      rw [uIcc_of_le t.property.1] at hh
      exact ⟨hh.1,hh.2.trans t.property.2⟩
    exact hz hz'
  have hd : D.driver=0 := by
    ext t c
    change G.driver ⟨t,t.property.1⟩ c=0
    rw [zero]; rfl
  have hfixed : PhysicalFixedSolution D.horizon_nonneg D.data
      (D.world.input (Q false).val) (historyPulse (D.pause true) (Q true).val)
      D.start.val D.driver (physicalPathValue x) := by
    refine ⟨start.symm,fun _ ↦ physical,hi,?_⟩
    have force : forcingInput H.coe_nonneg f hi D.start.val D.driver=
        ContinuousMap.const _ s := by
      ext t c
      change (D.start.val+(∫ z in (0:ℝ)..(t:ℝ), f z)+D.driver t) c=s c
      rw [hint t,hd]
      change (G.start.val+0+0) c=s c
      rw [start]
      simp
    change productReflection mindFloor (forcingInput H.coe_nonneg f hi D.start.val D.driver)=_
    rw [force]
    ext t c
    by_cases hc : mindFloor c=true
    · simp only [productReflection,ContinuousMap.pi_eval,hc,ite_true]
      change floorReflection (pathCoordinate (ContinuousMap.const _ s) c) t=s c
      have hn : 0 ≤ s c := by
        rcases c with ij | (i | (iba | il))
        · simp [mindFloor] at hc
        · exact physical.1 i
        · simp [mindFloor] at hc
        · simp [mindFloor] at hc
      have hz : floorRegulator (pathCoordinate (ContinuousMap.const _ s) c) t=0 := by
        apply le_antisymm
        · apply floorRegulator_le _ _ le_rfl
          intro z _
          change -s c ≤ 0
          linarith
        · exact (floorReflection_nonnegative _ _).1
      change s c+floorRegulator _ t=s c
      rw [hz,add_zero]
    · simp [productReflection,ContinuousMap.pi_eval,hc,pathCoordinate,physicalPathValue,x]
  have hx := physical_candidate_response D x Q hfixed
  intro t ht
  rw [physicalGlobal_state_eq G H t ht]
  have he := congrArg (fun y : C(HorizonTime (H:ℝ), PhysicalState N n T Λ) ↦
    (y.IccExtend H.coe_nonneg t).val) hx
  exact he.symm

/-- SR14's constant-state equivalence and complete writer equations.
Compatibility with native inputs/modes is supplied by the original coupled
continuation itself. No indifferent-world assumption is inferred. -/
theorem native_constant_iff_balance (E : StateExperiment Ω N n T Λ J)
    (G : PhysicalGlobalData N n T Λ) (coefficients : G.data=E.mind.drift)
    (zero : G.driver=0) (H : ℝ≥0) (s : MindState (Fin N) n T Λ)
    (physical : PhysicalMindState s) :
    ((∀ t ∈ Icc (0:ℝ) H, G.state t=s) ↔
      G.start.val=s ∧ (∀ᵐ t, t ∈ Ioo (0:ℝ) H →
        assembledDrift E.mind.drift (G.input t) (G.pulse t) s=0)) ∧
    (∀ u q, type_of% (writer_balance E u q s)) := by
  refine ⟨⟨?_,?_⟩,fun u q ↦ writer_balance E u q s⟩
  · intro state
    exact ⟨by simpa only [physicalGlobal_state_zero] using state 0 ⟨le_rfl,H.property⟩,
      (constant_native_balance E G coefficients zero H s state).1⟩
  · rintro ⟨start,balance⟩
    exact native_constant_of_balance G zero H s physical start (by
      simpa only [coefficients] using balance)

end
end MindFormal.ResponsiveConsequences
