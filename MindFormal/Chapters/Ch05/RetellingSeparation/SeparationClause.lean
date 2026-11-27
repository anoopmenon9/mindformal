import MindFormal.Chapters.Ch05.RetellingSeparation.PermutationExposure
import MindFormal.Example.RetellingSeparation.PermutationAnswers
import MindFormal.Example.RetellingSeparation.GainCounterexample
import MindFormal.Example.RetellingSeparation.SeparationEvent
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (ω : Ω)
local notation "P" => experiment s hs G hG Use.original false false Symmetric.preparation
local notation "Q" => permutedSeparationExperiment s hs G hG
local notation "R" => StateExperiment.supportHistory P ω
local notation "S" => fun swap ↦ StateExperiment.supportHistory (Q swap) ω

/-- Exact event observations throughout the entire continuing experiment,
with common receiver start and the separately permuted source preparation. -/
structure PermutationCertificate : Prop where
  common_receiver_start : ((Q false).start.state ω)=(P).start.state ω
  permuted_source_start : ((Q true).start.state ω)=physicalPermute (separationPermutation true)
    ((P).start.state ω)
  exact_state : ∀ swap,∀ t ∈ Icc (0:ℝ) horizon,
    (S swap).state t=state (separationPermutation swap) ((R).state t)
  exact_observations : ∀ swap,∀ t ∈ Icc (0:ℝ) horizon,
    (S swap).v t event 0 ()=(R).v t event 0 () ∧
      (S swap).x t event-(S swap).x t rival=(R).x t event-(R).x t rival
  exact_gain : ∀ swap,∀ t ∈ Icc (0:ℝ) horizon,actualGain (S swap) t=actualGain R t
  exact_event_input : ∀ swap,∀ t ∈ Icc (0:ℝ) horizon,(S swap).input t event=(R).input t event
  native_transport : ∀ swap c m,(((S swap).native horizon c).search m).event=
    permuteEvent (separationPermutation swap) (((R).native horizon c).search m).event
  original_answers : NativeAnswers P ω original
  permuted_answers : ∀ swap,NativeAnswers (Q swap) ω (permutedAnswer swap)
  permuted_focus : ∀ swap,∀ t ∈ Icc (0:ℝ) horizon,∀ i,
    (S swap).pulse t i=if i=event then 1 else 0
  original_focus : ∀ t ∈ Icc (0:ℝ) horizon,∀ i,(R).pulse t i=if i=event then 1 else 0
  original_margin : ∀ t ∈ Icc (0:ℝ) horizon,2/5<(R).x t event-(R).x t rival
  original_value : ∀ t ∈ Icc (0:ℝ) horizon,|(R).v t event 0 ()-1| ≤ innovationAllowance
  permuted_margin : ∀ swap,∀ t ∈ Icc (0:ℝ) horizon,2/5<(S swap).x t event-(S swap).x t rival
  permuted_value : ∀ swap,∀ t ∈ Icc (0:ℝ) horizon,|(S swap).v t event 0 ()-1| ≤ innovationAllowance
  receiver_clocks : 7<receiverExposure R original delay ∧ receiverExposure (S false) original
    delay<errorBudget
  detail_clocks : 6 < (∫ t in (0:ℝ)..delay,Retelling.detailLoss R original cue t)-
    (∫ t in (0:ℝ)..delay,Retelling.detailLoss (S false) original cue t)
  receiver_contrasts : 19<Retelling.detail R original replacement cue delay ∧
    Retelling.detail (S false) original replacement cue delay< -19
  initial_signed_forcing : Retelling.detailPhi R original replacement cue 0=5/2 ∧
    Retelling.detailPhi (S false) original replacement cue 0= -5/2
  forcing_integrals : 18<attenuatedForcing R delay ∧ attenuatedForcing (S false) delay< -18
  source_exposures : (∫ t in (0:ℝ)..delay,(R).p t source)=0 ∧
    (∫ t in (0:ℝ)..delay,(S true).p t source)=delay

theorem permutation_certificate
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hQ : ∀ swap, (Q swap).own.data.toPhysicalNoiseData.Good ω)
    (hW : ∀ swap, ∀ t ≤ horizon, (S swap).driver t = state (separationPermutation swap)
      ((R).driver t)) :
    PermutationCertificate s hs G hG ω where
  common_receiver_start := receiver_preparation_same
  permuted_source_start := rfl
  exact_state := fun swap ↦ separation_state_path s hs G hG swap ω hP (hQ swap) hb (hW swap)
  exact_observations := fun swap ↦ separation_event_observations s hs G hG swap ω hP (hQ swap) hb
    (hW swap)
  exact_gain := fun swap ↦ separation_gain s hs G hG swap ω hP (hQ swap) hb (hW swap)
  exact_event_input := by
    intro swap t ht
    have hh := separation_inputs s hs G hG swap ω hP (hQ swap) hb (hW swap) t ht event
    have he : separationPermutation swap event=event := by
      cases swap <;> norm_num
        [separationPermutation,Equiv.swap_apply_def,event,original,replacement,cue,source]
    simpa only [he] using hh
  native_transport := fun swap ↦ separation_native_events s hs G hG swap ω hP (hQ swap) hb (hW swap)
  original_answers := symmetric_native_answers s hs G hG ω hP hb
  permuted_answers := fun swap ↦ permuted_native_answers s hs G hG swap ω hP (hQ swap) hb (hW swap)
  permuted_focus := fun swap ↦ permuted_focus s hs G hG swap ω hP (hQ swap) hb (hW swap)
  original_focus := Symmetric.complete_native_focus s hs G hG Use.original false false ω hP hb
    (Or.inl rfl)
  original_margin := fun t ht ↦ Symmetric.complete_confidence_margin s hs G hG Use.original false
    false ω hP hb (Or.inl rfl) t ht
  original_value := fun t ht ↦ Symmetric.event_value_retention s hs G hG Use.original false false
    ω hP hb t ht
  permuted_margin := by
    intro swap t ht
    rw [(separation_event_observations s hs G hG swap ω hP (hQ swap) hb (hW swap) t ht).2]
    exact Symmetric.complete_confidence_margin s hs G hG Use.original false false ω hP hb (Or.inl
      rfl) t ht
  permuted_value := by
    intro swap t ht
    rw [(separation_event_observations s hs G hG swap ω hP (hQ swap) hb (hW swap) t ht).1]
    exact Symmetric.event_value_retention s hs G hG Use.original false false ω hP hb t ht
  receiver_clocks := receiver_exposures s hs G hG ω hP (hQ false) hb (hW false)
  detail_clocks := receiver_detail_clocks s hs G hG ω hP (hQ false) hb (hW false)
  receiver_contrasts := receiver_contrasts s hs G hG ω hP (hQ false) hb (hW false)
  initial_signed_forcing := receiver_initial_phi s hs G hG ω hP (hQ false) hb (hW false)
  forcing_integrals := receiver_forcing_integrals s hs G hG ω hP (hQ false) hb (hW false)
  source_exposures := source_exposures s hs G hG ω hP hb (hQ true) (hW true)

def SeparationWitness (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (failure : ℝ) : Prop :=
  ∃ (s : ℝ) (hs : 0<s),InstanceAdmission (mind s) ∧
    ∃ good : Set Ω,MeasurableSet good ∧ 1-failure≤G.μ.real good ∧
      ∀ ω ∈ good,PermutationCertificate s hs G hG ω ∧ GainCounterexample s hs G hG ω

theorem separation_witness (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    {failure : ℝ} (hf : 0 < failure) (hf1 : failure < 1 / 10) : SeparationWitness G hG failure := by
  let s := noiseSize failure
  let hs := noiseSize_positive hf hf1
  obtain ⟨good,hm,hp,hgood⟩ := separation_joint_event G hG hf hf1
  refine ⟨s,hs,admission hs,good,hm,hp,?_⟩
  intro ω hω
  have hall := hgood ω hω
  have hP := hall.1 5
  change (experiment s hs G hG Use.original false false
    Symmetric.preparation).own.data.toPhysicalNoiseData.Good ω ∧
    (∀ t ≤ horizon,∀ c,|((experiment s hs G hG Use.original false false
      Symmetric.preparation).supportHistory ω).driver t c| ≤ innovationAllowance) ∧ _ at hP
  have hL := hall.1 0
  change (experiment s hs G hG Use.original false false
    preparation).own.data.toPhysicalNoiseData.Good ω ∧
    (∀ t ≤ horizon,∀ c,|((experiment s hs G hG Use.original false false
      preparation).supportHistory ω).driver t c| ≤ innovationAllowance) ∧ _ at hL
  have hH := hall.1 6
  change (experiment s hs G hG Use.switched false true
    preparation).own.data.toPhysicalNoiseData.Good ω ∧
    (∀ t ≤ horizon,∀ c,|((experiment s hs G hG Use.switched false true preparation).supportHistory
      ω).driver t c| ≤ innovationAllowance) ∧ _ at hH
  refine ⟨permutation_certificate s hs G hG ω hP.1 hP.2.1
    (fun swap ↦ (hall.2 swap).1) (fun swap ↦ (hall.2 swap).2),
    gain_counterexample s hs G hG ω hL.1 hH.1 hL.2.1 hH.2.1 ?_⟩
  intro t ht
  funext c
  exact (hH.2.2 t ht c).trans (hL.2.2 t ht c).symm
end
end MindFormal.RetellingSeparation
