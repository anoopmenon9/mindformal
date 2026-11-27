import MindFormal.Example.RetellingSeparation.PermutationObservations
import MindFormal.Chapters.Ch05.RetellingSeparation.ForcingIntegral
import MindFormal.Chapters.Ch05.RetellingSeparation.InitialPhi
import MindFormal.Example.RetellingSeparation.NativeAnswers
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def receiverExposure (R : PhysicalGlobalData 15 1 Unit Unit) (i : Contents) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t,ProjectedHistory.loss R i u

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (ω : Ω)
local notation "P" => experiment s hs G hG Use.original false false Symmetric.preparation
local notation "Q" => permutedSeparationExperiment s hs G hG false
local notation "R" => StateExperiment.supportHistory P ω
local notation "S" => StateExperiment.supportHistory Q ω
theorem receiver_exposures
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation false) ((R).driver t)) :
    7 < receiverExposure R original delay ∧ receiverExposure S original delay < errorBudget := by
  have hp := (Symmetric.delay_used_clock s hs G hG Use.original false false ω hP hb original
    (Or.inl ⟨rfl,rfl⟩)).1
  have hu := Symmetric.delay_unused_clock s hs G hG Use.original false false ω hP hb delay
    ⟨by linarith [delay_gt],le_rfl⟩ replacement (Or.inr rfl)
    (by intro u hu; simp [ordinaryInput,original,replacement])
  have he : receiverExposure S original delay=receiverExposure R replacement delay := by
    unfold receiverExposure
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show (0:ℝ)≤delay by linarith [delay_gt])] at hu
    have hh := separation_receiver_loss s hs G hG false ω hP hQ hb hW u
      ⟨hu.1,hu.2.trans (by norm_num [horizon,delay,questionLength,epsilon])⟩ original
    simpa [separationPermutation,Equiv.swap_apply_def,original,replacement] using hh
  rw [he]
  refine ⟨hp,?_⟩
  have hn : (3/20)*epsilon+8*innovationAllowance*delay < errorBudget := by
    norm_num [epsilon,innovationAllowance,delay,questionLength,errorBudget]
  exact hu.trans_lt hn

theorem receiver_detail_clocks
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation false) ((R).driver t)) :
    6 < (∫ t in (0:ℝ)..delay,Retelling.detailLoss R original cue t)-
      (∫ t in (0:ℝ)..delay,Retelling.detailLoss S original cue t) := by
  have hD : (0:ℝ)≤delay := by linarith [delay_gt]
  have he : (∫ t in (0:ℝ)..delay,Retelling.detailLoss R original cue t)-
      (∫ t in (0:ℝ)..delay,Retelling.detailLoss S original cue t)=
      receiverExposure R original delay-receiverExposure S original delay := by
    unfold receiverExposure
    rw [← intervalIntegral.integral_sub (Retelling.detailLoss_integrable R original cue hD)
      (Retelling.detailLoss_integrable S original cue hD),
      ← intervalIntegral.integral_sub (ProjectedHistory.loss_integrable R original hD)
        (ProjectedHistory.loss_integrable S original hD)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hD] at ht
    have htH : t ∈ Icc 0 (horizon:ℝ) :=
      ⟨ht.1,ht.2.trans (by norm_num [horizon,delay,questionLength,epsilon])⟩
    have hg := separation_gain s hs G hG false ω hP hQ hb hW t htH
    have hp := separation_presence s hs G hG false ω hP hQ hb hW t htH cue
    have hx : (S).x t cue=(R).x t cue := by
      change mindActivity ((S).state t) cue=mindActivity ((R).state t) cue
      rw [separation_state_path s hs G hG false ω hP hQ hb hW t htH,ContentPermutation.activity]
      norm_num [separationPermutation,Equiv.swap_apply_def,cue,original,replacement]
    have hpc : (S).p t cue=(R).p t cue := by
      simpa [separationPermutation,Equiv.swap_apply_def,cue,original,replacement] using hp
    change actualGain R t * ((1-((1/2:ℚ):ℝ))*(R).p t cue*(R).x t cue+
      ((1/2:ℚ):ℝ)*(R).x t original)-
      actualGain S t * ((1-((1/2:ℚ):ℝ))*(S).p t cue*(S).x t cue+
      ((1/2:ℚ):ℝ)*(S).x t original)=
      actualGain R t * (((1/2:ℚ):ℝ)*(R).x t original)-
      actualGain S t * (((1/2:ℚ):ℝ)*(S).x t original)
    rw [hg,hpc,hx]
    ring
  rw [he]
  have hh := receiver_exposures s hs G hG ω hP hQ hb hW
  have hE : errorBudget < (1:ℝ) := by norm_num [errorBudget,epsilon]
  linarith [hh.1,hh.2]


theorem receiver_contrasts
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation false) ((R).driver t)) :
    19 < Retelling.detail R original replacement cue delay ∧
      Retelling.detail S original replacement cue delay < -19 := by
  have hw := (Symmetric.delay_used_cue s hs G hG Use.original false false ω hP hb original
    (Or.inl ⟨rfl,rfl⟩)).1
  have hu := Symmetric.delay_unused_cue s hs G hG Use.original false false ω hP hb delay
    ⟨by linarith [delay_gt],le_rfl⟩ replacement (Or.inr rfl)
    (by intro u hu; simp [ordinaryInput,original,replacement])
  have hi : Symmetric.initialRelation replacement cue=7 := by
    norm_num [Symmetric.initialRelation,original,replacement,cue]
  rw [hi] at hu
  have hn : Symmetric.unusedWriteBill < (1:ℝ) := by
    norm_num [Symmetric.unusedWriteBill,epsilon,innovationAllowance]
  have hp : 19 < Retelling.detail R original replacement cue delay := by
    unfold Retelling.detail
    linarith [abs_le.mp hu |>.2]
  have he : Retelling.detail S original replacement cue delay=
      -Retelling.detail R original replacement cue delay := by
    unfold Retelling.detail PhysicalGlobalData.W
    rw [separation_state_path s hs G hG false ω hP hQ hb hW delay
      ⟨by linarith [delay_gt],by norm_num [horizon,delay,questionLength,epsilon]⟩]
    simp only [ContentPermutation.relation]
    norm_num [separationPermutation,Equiv.swap_apply_def,original,replacement,cue]
  exact ⟨hp,by rw [he]; linarith⟩

theorem receiver_forcing_integrals
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation false) ((R).driver t)) :
    18 < attenuatedForcing R delay ∧ attenuatedForcing S delay < -18 := by
  have hD : (0:ℝ)≤delay := by linarith [delay_gt]
  have hzR : Retelling.detail R original replacement cue 0=0 := by
    unfold Retelling.detail PhysicalGlobalData.W
    rw [experiment_initial]
    norm_num [mindRelation,Symmetric.preparation,Symmetric.preparedState,
      Symmetric.initialRelation,original,replacement,cue]
  have hzS : Retelling.detail S original replacement cue 0=0 := by
    unfold Retelling.detail PhysicalGlobalData.W
    rw [separation_state_path s hs G hG false ω hP hQ hb hW 0 (by norm_num)]
    rw [experiment_initial]
    norm_num [ContentPermutation.state, ContentPermutation.coord, separationPermutation,
      Equiv.swap_apply_def,
      mindRelation,Symmetric.preparation,Symmetric.preparedState,
      Symmetric.initialRelation,original,replacement,cue]
  have hbr (u : ℝ) (hu : u ∈ Icc (0:ℝ) delay) (c : Coord) :
      |(R).driver u.toNNReal c| ≤ innovationAllowance :=
    hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
      (hu.2.trans (by norm_num [horizon,delay,questionLength,epsilon]))) c
  have hbs (u : ℝ) (hu : u ∈ Icc (0:ℝ) delay) (c : Coord) :
      |(S).driver u.toNNReal c| ≤ innovationAllowance := by
    rw [hW u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
      (hu.2.trans (by norm_num [horizon,delay,questionLength,epsilon])))]
    exact hbr u hu (coord (separationPermutation false) c)
  have hfr := attenuated_forcing_error P ω hD innovationAllowance allowance_pos.le hbr hzR
  have hfs := attenuated_forcing_error Q ω hD innovationAllowance allowance_pos.le hbs hzS
  have hc := receiver_contrasts s hs G hG ω hP hQ hb hW
  have hn : 4*innovationAllowance < (1:ℝ) := by norm_num [innovationAllowance,epsilon]
  constructor <;> linarith [abs_le.mp hfr |>.1,abs_le.mp hfr |>.2,
    abs_le.mp hfs |>.1,abs_le.mp hfs |>.2,hc.1,hc.2]

theorem receiver_initial_phi
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation false) ((R).driver t)) :
    Retelling.detailPhi R original replacement cue 0=5/2 ∧
      Retelling.detailPhi S original replacement cue 0= -5/2 := by
  have ht : (0:ℝ) ∈ Ico (0:ℝ) delay := ⟨le_rfl,by linarith [delay_gt]⟩
  have hi := Symmetric.actual_delay_input s hs G hG Use.original false false ω hP 0 ht
  have hid : (R).input 0 original=5 := by
    rw [hi]; norm_num [Symmetric.delayInput,ordinaryInput,original,replacement,event,primary]
  have hib : (R).input 0 replacement=0 := by
    rw [hi]; norm_num [Symmetric.delayInput,ordinaryInput,original,replacement,event,primary]
  have hqd : (R).pulse 0 original=0 := by
    simpa [original,event] using Symmetric.delay_native_focus s hs G hG Use.original false false ω
      hP hb
      0 ⟨le_rfl,ht.2.le⟩ original
  have hqb : (R).pulse 0 replacement=0 := by
    simpa [replacement,event] using Symmetric.delay_native_focus s hs G hG Use.original false
      false ω hP hb
      0 ⟨le_rfl,ht.2.le⟩ replacement
  have hsid : (S).input 0 original=0 := by
    rw [separation_inputs s hs G hG false ω hP hQ hb hW 0 (by norm_num)]
    simpa [separationPermutation,Equiv.swap_apply_def,original,replacement] using hib
  have hsib : (S).input 0 replacement=5 := by
    rw [separation_inputs s hs G hG false ω hP hQ hb hW 0 (by norm_num)]
    simpa [separationPermutation,Equiv.swap_apply_def,original,replacement] using hid
  have hsqd : (S).pulse 0 original=0 := by
    rw [separation_pulses s hs G hG false ω hP hQ hb hW 0 (by norm_num)]
    simpa [separationPermutation,Equiv.swap_apply_def,original,replacement] using hqb
  have hsqb : (S).pulse 0 replacement=0 := by
    rw [separation_pulses s hs G hG false ω hP hQ hb hW 0 (by norm_num)]
    simpa [separationPermutation,Equiv.swap_apply_def,original,replacement] using hqd
  have hzS : (S).state 0=Symmetric.preparation.val := by
    rw [separation_state_path s hs G hG false ω hP hQ hb hW 0 (by norm_num),experiment_initial]
    exact congrArg Subtype.val receiver_preparation_same
  constructor
  · simpa using symmetric_initial_phi s R rfl
      (experiment_initial s hs G hG Use.original false false Symmetric.preparation ω)
      ⟨hqd,hqb⟩ 5 0 hid hib
  · simpa using symmetric_initial_phi s S rfl hzS ⟨hsqd,hsqb⟩ 0 5 hsid hsib

theorem source_exposures
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hQ' : (permutedSeparationExperiment s hs G hG true).own.data.toPhysicalNoiseData.Good ω)
    (hW' : ∀ t ≤ horizon,
      ((permutedSeparationExperiment s hs G hG true).supportHistory ω).driver t =
        state (separationPermutation true) ((R).driver t)) :
    (∫ u in (0:ℝ)..delay,(R).p u source)=0 ∧
      (∫ u in (0:ℝ)..delay,
        ((permutedSeparationExperiment s hs G hG true).supportHistory ω).p u source)=delay := by
  have hD : (0:ℝ)≤delay := by linarith [delay_gt]
  have hplateau := Symmetric.trace_plateaus s hs G hG Use.original false false ω hb
  constructor
  · calc
      _ = ∫ _u in (0:ℝ)..delay,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hD] at hu
        change (R).p u source=0
        rw [hplateau u ⟨hu.1,hu.2.trans (by norm_num [horizon,delay,questionLength,epsilon])⟩]
        norm_num [Symmetric.preparedPresence,source,cue,original,replacement]
      _ = _ := by simp
  · calc
      _ = ∫ _u in (0:ℝ)..delay,(1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hD] at hu
        have huH : u ∈ Icc 0 (horizon:ℝ) :=
          ⟨hu.1,hu.2.trans (by norm_num [horizon,delay,questionLength,epsilon])⟩
        change ((permutedSeparationExperiment s hs G hG true).supportHistory ω).p u source=1
        rw [separation_presence s hs G hG true ω hP hQ' hb hW' u huH source,hplateau u huH]
        norm_num [Symmetric.preparedPresence, separationPermutation, Equiv.swap_apply_def, source,
          cue, original, replacement]
      _ = _ := by simp
end
end MindFormal.RetellingSeparation
