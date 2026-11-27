import MindFormal.Example.ValueWitnesses.DiagnosticReference
import MindFormal.Chapters.Ch08.DiagnosticDrift

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ValueWitnesses.DiagnosticPair
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The contrast of the constructed native-compatible reference is
constant despite continuing activity, relation and individual value writing. -/
theorem coupled_read (reward : Bool) (t : ℝ) (ht : 0 ≤ t) :
    mind.reads.output (physicalReadState 0 ((coupledReference reward).realPath t)) =
      if reward then 2 else -2 := by
  let R := coupledReference reward
  have heta (b : Fin 2) : R.data.η b = 1 := by
    norm_num [R,coupledReference,mind,ChoicePreparations.Awareness.mind,
      ChoicePreparations.Awareness.data,RationalMind.toInstance,EquationInstance.drift]
  have he := actual_swap_contrast R t ht 0 () 0 1
    (by rw [heta]; norm_num) (by rw [heta]; norm_num) (fun _ ↦ rfl)
  rw [physicalGlobal_state_zero R] at he
  simp only [heta,div_one] at he
  rw [(ChoicePreparations.Awareness.reads 1 _).1]
  change mindValue (R.state t) 0 0 ()-mindValue (R.state t) 0 1 () = _
  cases reward <;>
    norm_num [R,coupledReference,start,state,mindValue] at he ⊢ <;> linarith

theorem compatible_read (reward : Bool) (H : ℝ≥0) (t : ℝ)
    (ht : t ∈ Icc 0 (H:ℝ)) :
    mind.reads.output (physicalReadState 0 ((compatibleReference reward H).realPath t)) =
      if reward then 2 else -2 := by
  have he : (compatibleReference reward H).realPath t = (coupledReference reward).realPath t := by
    apply Subtype.ext
    exact (congrArg Subtype.val (physicalGlobal_realPath_eq (coupledReference reward) H t ht)).symm
  rw [he]
  exact coupled_read reward t ht.1

theorem coupled_guard (reward : Bool) (t : ℝ) (i : Fin 2) :
    (coupledReference reward).reads.guards false ((coupledReference reward).realPath t) i =
      if i = 0 then mind.reads.output
        (physicalReadState i ((coupledReference reward).realPath t))-1 else -1 := by
  simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,Bool.false_eq_true,ite_false]
  change (if mind.reads.outputs i then _-mind.reads.actionBar else -1) = _
  have ho : mind.reads.outputs i = decide (i = 0) := rfl
  have hb : mind.reads.actionBar = 1 := by norm_num [mind,ChoicePreparations.Awareness.mind,
    ChoicePreparations.Awareness.data,RationalMind.toInstance]
  simp only [ho,hb,decide_eq_true_eq]
  rfl

/-- The references have a common release zero. Cost is strictly
unqualified throughout any finite window; the reward record is immediate. -/
theorem compatible_reference_events (H : ℝ≥0) :
    ((((coupledReference false).native H false).search 0).event = none) ∧
    ((((coupledReference true).native H false).search 0).event = some (0,0)) := by
  constructor
  · apply (native_none_iff _).mpr
    intro t ht i
    rw [(coupledReference false).native H false |>.initial_release] at ht
    rw [coupled_guard]
    split_ifs with hi
    · subst i
      rw [coupled_read false t ht.1]
      norm_num
    · norm_num
  · let S := (coupledReference true).native H false
    apply (native_event_iff (S.search 0) 0).mpr
    refine ⟨by rw [S.initial_release],H.coe_nonneg,?_,?_,?_,?_⟩
    · rw [coupled_guard,ite_eq_left rfl,coupled_read true 0 le_rfl]
      norm_num
    · intro s hs hslt
      rw [S.initial_release] at hs
      exact False.elim ((not_lt_of_ge hs) hslt)
    · intro j hj
      have hj0 : j = 0 := by
        by_contra hn
        rw [coupled_guard,ite_eq_right hn] at hj
        norm_num at hj
      subst j
      exact le_rfl
    · intro j _ _
      exact Fin.zero_le j

theorem compatible_reference_margins (H : ℝ≥0) :
    (∀ t ∈ Icc (0:ℝ) H,
      mind.reads.output (physicalReadState 0 ((compatibleReference false H).realPath t)) <
        mind.reads.actionBar-2*(1/4)) ∧
    mind.reads.actionBar+2*(1/4) <
      mind.reads.output (physicalReadState 0 ((compatibleReference true H).realPath 0)) := by
  have hb : mind.reads.actionBar = 1 := by norm_num [mind,ChoicePreparations.Awareness.mind,
    ChoicePreparations.Awareness.data,RationalMind.toInstance]
  constructor
  · intro t ht
    rw [compatible_read false H t ht,hb]
    norm_num
  · rw [compatible_read true H 0 ⟨le_rfl,H.coe_nonneg⟩,hb]
    norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One event protects the actual samples and the reference margins.
It also retains the returned stream and the interval of unchosen correction. -/
theorem diagnostic_complete_event (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω,MeasurableSet good ∧ (3/4:ℝ) < G.μ.real good ∧
      ∀ᵐ ω ∂G.μ,ω ∈ good →
        ((((nativeHistory false G hG ω).native (1/16000) false).search 0).event = none) ∧
        ((((nativeHistory true G hG ω).native (1/16000) false).search 0).event = some (0,0)) ∧
        (∀ reward t,t ∈ Icc (0:ℝ) (1/16000) →
          |mind.reads.output (physicalReadState 0 ((nativeHistory reward G hG ω).realPath t))-
            mind.reads.output (physicalReadState 0
              ((compatibleReference reward (1/16000)).realPath t))|
              ≤ 1/4) ∧
        (∀ t ∈ Icc (0:ℝ) (1/16000),(nativeHistory false G hG ω).input t 1 = 1) ∧
        (∀ t ∈ Ioc (0:ℝ) (1/16000),(nativeHistory true G hG ω).input t 1 = 2) ∧
        (∃ h : ℝ,0 < h ∧ h ≤ 1/16000 ∧ ∀ t ∈ Icc (0:ℝ) h,
          assembledDrift (nativeHistory false G hG ω).data
            ((nativeHistory false G hG ω).input t) ((nativeHistory false G hG ω).pulse t)
            ((nativeHistory false G hG ω).state t) (.inr (.inr (.inl (0,0,())))) < -1/4) := by
  let := G.probability
  obtain ⟨good,hm,_,hmass,hnoise⟩ := noise_excursion_event (readNoise G).driver
    (1/16000) (fun _ ↦ 1/8) (fun _ ↦ by norm_num)
    univ univ MeasurableSet.univ MeasurableSet.univ (Filter.Eventually.of_forall fun _ ↦ mem_univ _)
    (εu := 0) (by simp)
  have he : (readNoise G).driver.failure (1/16000) (fun _ ↦ 1/8) =
      sourceExcursionFailure (1/16000) (fun _ : Fin 2 ↦ 1/8) := rfl
  rw [he,zero_add,min_eq_right (by linarith [read_noise_failure])] at hmass
  refine ⟨good,hm,by linarith [read_noise_failure],?_⟩
  filter_upwards [native_output false G hG,native_output true G hG,
    physicalBrownian_good_ae (experiment false G hG).data.toPhysicalNoiseData,
    physicalBrownian_good_ae (experiment true G hG).data.toPhysicalNoiseData]
      with ω hcost hreward hc hr hg
  have hn := read_noise_bound G (1/16000) ω (hnoise ω hg)
  have hnone := cost_none G hG (1/16000) ω hcost (fun t ht ↦
    (hn t ht).trans (by norm_num))
  refine ⟨hnone,reward_event_zero G hG (1/16000) ω,?_,
    no_action_no_diagnostic G hG _ ω hc hnone,
    action_gives_diagnostic G hG (1/16000) ω hr,
    continuing_native_correction G hG _ le_rfl ω hc hnone⟩
  intro reward t ht
  have hout' : mind.reads.output (physicalReadState 0 ((nativeHistory reward G hG ω).realPath t)) =
      (if reward then 2 else -2)+EnteringNullContrast.innovation G 0 1 1 t.toNNReal ω := by
    cases reward
    · exact hcost t ht.1
    · exact hreward t ht.1
  rw [hout',compatible_read reward (1/16000) t ht,add_sub_cancel_left]
  exact hn t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)

end
end MindFormal.ValueWitnesses.DiagnosticPair
