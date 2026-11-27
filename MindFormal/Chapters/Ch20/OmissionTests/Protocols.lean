import MindFormal.Chapters.Ch20.OmissionTests.LaterRead

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! 04.18's two later-test procedures. All hypotheses below are primitive
data or uniform coefficient/reference enclosures. The own-noise event,
retained links, complete targets and native answer are derived together. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- D2 plus the entire post-examination write and innovation bill. -/
def omissionContinuedUpper (w0 a f h drift noise : ℝ) : ℝ :=
  w0*Real.exp (-a*h)+f/a*(1-Real.exp (-a*h))+2*noise+drift+2*noise

section Protocol
variable (continuing : Bool) (correct wrong cue alternative : Fin N)
local notation "winner" => (ite (continuing = true) wrong correct)
local notation "loser" => (ite (continuing = true) correct wrong)
local notation "winnerCue" => (ite (continuing = true) alternative cue)
local notation "loserCue" => (ite (continuing = true) cue alternative)

/-- One procedure, stop or continue, with the original native clock.
The retained winning link is obtained from its complete writer. The losing
link is bounded by D2 and its subsequent writes in the continuation, and
by its full write budget in the stop procedure. No later strength or winner
is an assumption. -/
theorem omission_protocol_event (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (hH : H ≤ E.horizon) (R : Ω → LearningReference E.mind.drift H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance failure : ℝ}
    (hallow : ∀ j, 0 < allowance j) (hstream : MeasurableSet stream)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (hstart : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (hd0 : 0 ≤ d0) (hL : 0 ≤ L) (hdelta : 0 ≤ delta)
    (hmismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (hbudget : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ),
      (∫ z in (0:ℝ)..(t:ℝ), mismatch ω z) ≤ delta)
    (hdrift : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        learningForcing E.mind.drift H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (hloading : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ j,
      ∑ k, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) j k)^2 ≤ loading j^2)
    (hclearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance)
    (hne : correct ≠ wrong)
    (slot : ℕ) {h p U a f w0 v0 lowerLink upperLink : ℝ}
    (Fcorrect Falt : ℝ → ℝ)
    (hh : 0 ≤ h) (hhp : h ≤ p) (hpU : p ≤ U) (hUH : U ≤ H)
    (ha : 0 < a) (hf : 0 ≤ f) (hw0 : 0 ≤ w0)
    (hFc : ∀ t ∈ Icc (if continuing then h else 0) U, 0 ≤ Fcorrect t)
    (hFa : ∀ t ∈ Icc (0:ℝ) U, 0 ≤ Falt t)
    (hFci : IntervalIntegrable Fcorrect volume (if continuing then h else 0) U)
    (hFai : IntervalIntegrable Falt volume 0 U)
    (hinit : ∀ ω ∈ stream,
      mindRelation (E.start.state ω).val correct cue = w0 ∧
      mindRelation (E.start.state ω).val wrong alternative = v0)
    (hweakening : continuing = true → ∀ ω ∈ stream,
      ∀ t : HorizonTime (H:ℝ), (t:ℝ) ≤ h →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      let gain := E.mind.gain (fun k b ↦ |assembledResidual E.mind.drift
        ((E.supportHistory ω).input t) s k b|)
      let pr := E.mind.presence (mindTrace s cue)
      let er := E.mind.drive ((E.supportHistory ω).input t correct)
        ((E.supportHistory ω).pulse t correct) (mindValue s correct)
      er = 0 ∧ a ≤ writerLoss E.mind.β gain pr (mindActivity s cue) (mindActivity s correct) ∧
        writerForcing E.mind.β gain pr 0
          (∑ j ∈ Finset.univ.erase cue, mindRelation s correct j*mindActivity s j)
          (mindActivity s correct) ≤ f)
    (hcorrectWrites : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ),
      (if continuing then h else 0) ≤ (t:ℝ) → (t:ℝ) ≤ U →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s (.inl (correct,cue))| ≤ Fcorrect t)
    (haltWrites : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), (t:ℝ) ≤ U →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s (.inl (wrong,alternative))| ≤ Falt t)
    (hlo : 0 ≤ lowerLink) (hhi : 0 ≤ upperLink)
    (hpaidLower : lowerLink ≤ if continuing then
      v0-(∫ t in (0:ℝ)..U, Falt t)-2*allowance (.inl (wrong,alternative)) else
      w0-(∫ t in (0:ℝ)..U, Fcorrect t)-2*allowance (.inl (correct,cue)))
    (hpaidUpper : (if continuing then
      omissionContinuedUpper w0 a f h (∫ t in h..U, Fcorrect t) (allowance (.inl (correct,cue))) else
      v0+(∫ t in (0:ℝ)..U, Falt t)+2*allowance (.inl (wrong,alternative))) ≤ upperLink)
    {cueLower cueUpper restLower restUpper loadLower loadUpper lower start : ℝ}
    (upper startUpper valueBill : Fin N → ℝ)
    (hcueLower : 0 ≤ cueLower) (hloadLower : 0 < loadLower)
    (hreadCoefficients : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), (t:ℝ) ∈ Icc p U →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      cueLower ≤ mindActivity s winnerCue ∧ mindActivity s loserCue ≤ cueUpper ∧
      restLower ≤ otherInput E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s winner winnerCue ∧
      otherInput E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s loser loserCue ≤ restUpper ∧
      otherLoad E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s winner ≤ loadUpper ∧
      loadLower ≤ otherLoad E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s loser)
    (hreadLower : lower ≤ max (E.mind.transform.ψ (lowerLink*cueLower+restLower)/
      (E.mind.transform.ψ (lowerLink*cueLower+restLower)+loadUpper)-E.mind.activity.g) 0)
    (hreadUpper : max (E.mind.transform.ψ (upperLink*cueUpper+restUpper)/
      (E.mind.transform.ψ (upperLink*cueUpper+restUpper)+loadLower)-E.mind.activity.g) 0 ≤
        upper loser)
    (hotherOutputs : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), (t:ℝ) ∈ Icc p U →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ i, i ≠ winner → i ≠ loser →
      E.mind.reads.outputs i = true →
      normalizedTarget E.mind.activity.σ E.mind.activity.g
        (assembledInputs E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s) i ≤ upper i)
    (hvalue : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), (t:ℝ) ∈ Icc p U →
      ∀ s : MindState (Fin N) n T Λ, ∀ hs : PhysicalMindState s,
      ‖s-(R ω).path t‖ ≤ clearance → ∀ i,
      |E.mind.reads.output (physicalReadState i ⟨s,hs⟩)-mindActivity s i| ≤ valueBill i)
    (hreadStart : ∀ ω ∈ stream,
      start+2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) ≤
        mindActivity ((R ω).path ⟨p,hh.trans hhp,hpU.trans hUH⟩) winner ∧
      ∀ i, i ≠ winner → E.mind.reads.outputs i = true →
        mindActivity ((R ω).path ⟨p,hh.trans hhp,hpU.trans hUH⟩) i+
          2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) ≤ startUpper i)
    {restBegin restEnd residual : ℝ} (restStart restTarget : Fin N → ℝ)
    (hr0 : 0 ≤ restBegin) (hrr : restBegin ≤ restEnd) (hrp : restEnd ≤ p)
    (hrestStart : ∀ ω ∈ stream, ∀ i,
      mindActivity ((R ω).path ⟨restBegin,hr0,hrr.trans (hrp.trans (hpU.trans hUH))⟩) i+
        2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) ≤ restStart i)
    (hquiet : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), (t:ℝ) ∈ Icc restBegin restEnd →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ i,
      normalizedTarget E.mind.activity.σ E.mind.activity.g
        (assembledInputs E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s) i ≤ restTarget i)
    (htail : ∀ i, referenceActivity E.mind.activity.ν (restTarget i) (restStart i) (restEnd-restBegin)+
      4*allowance (.inr (.inl i)) ≤ residual)
    (hrelease : ∀ ω ∈ stream,
      0 ≤ ((E.supportHistory ω).native H false).release slot ∧
        ((E.supportHistory ω).native H false).release slot ≤ U)
    (hearly : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), (t:ℝ) < p →
      ∀ s : MindState (Fin N) n T Λ, ∀ hs : PhysicalMindState s,
      ‖s-(R ω).path t‖ ≤ clearance → ∀ i, E.mind.reads.outputs i = true →
      E.mind.reads.output (physicalReadState i ⟨s,hs⟩) < E.mind.reads.actionBar)
    (hout : E.mind.reads.outputs winner = true)
    (hstartBelow : start < E.mind.reads.actionBar+valueBill winner+
      4*allowance (.inr (.inl winner)))
    (hgap : E.mind.reads.actionBar+valueBill winner+4*allowance (.inr (.inl winner)) < lower)
    (hdeadline : passageTime E.mind.activity.ν lower start
      (E.mind.reads.actionBar+valueBill winner+4*allowance (.inr (.inl winner))) ≤ U-p)
    (hexclude : ∀ i, i ≠ winner → E.mind.reads.outputs i = true →
      max (startUpper i) (upper i)+4*allowance (.inr (.inl i))+valueBill i <
        E.mind.reads.actionBar) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ j ∈ Finset.univ.filter (fun j ↦ loading j ≠ 0),
        2*Real.exp (-(allowance j^2/(2*loading j^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc p U, lowerLink ≤ (E.supportHistory ω).W t winner winnerCue ∧
          (E.supportHistory ω).W t loser loserCue ≤ upperLink) ∧
        (∃ t ∈ Icc p U, E.supportRecord H false slot ω = (t,Sum.inl winner)) ∧
        (E.supportRecord H false slot ω).2 ≠ Sum.inl loser ∧
        (∀ i, (E.supportHistory ω).x restEnd i ≤ residual) := by
  classical
  have hp := hh.trans hhp
  have hwinlose : winner ≠ loser := by
    cases continuing
    · simpa only [Bool.false_eq_true,ite_false] using hne
    · simpa only [ite_true] using Ne.symm hne
  obtain ⟨good,hgm,hgs,hgp,hpath⟩ := E.full_reference_event H hH R stream allowance loading
    mismatch hallow hstream hmass hstart hd0 hL hdelta hmismatch hbudget hdrift hloading hclearance
  refine ⟨good,hgm,hgs,hgp,fun ω hω ↦ ?_⟩
  have hpstate := hpath ω hω
  refine ⟨hpstate.1,?_⟩
  have hcoordsAll (t : HorizonTime (H:ℝ)) (i : Fin N) :
      |(E.supportHistory ω).x t i-mindActivity ((R ω).path t) i| ≤
        2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) := by
    have he := norm_le_pi_norm ((E.supportHistory ω).state t-(R ω).path t) (.inr (.inl i))
    have he' : |(E.supportHistory ω).x t i-mindActivity ((R ω).path t) i| ≤
        ‖(E.supportHistory ω).state t-(R ω).path t‖ := by
      simpa only [Real.norm_eq_abs,Pi.sub_apply,PhysicalGlobalData.x,mindActivity] using he
    exact he'.trans (hpstate.2.1 t).1
  have hξ (s : ℝ) (hs : s ∈ Icc (0:ℝ) H) (j) :
      |(E.supportHistory ω).driver s.toNNReal j| ≤ allowance j :=
    (hpstate.2.2 _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) j).le
  have hinitial : (E.supportHistory ω).W 0 correct cue = w0 ∧
      (E.supportHistory ω).W 0 wrong alternative = v0 := by
    change mindRelation ((E.supportHistory ω).state 0) correct cue = w0 ∧
      mindRelation ((E.supportHistory ω).state 0) wrong alternative = v0
    rw [physicalGlobal_state_zero]
    exact hinit ω (hgs hω)
  have hincNoise {s t : ℝ} (hs : s ∈ Icc (0:ℝ) H) (ht : t ∈ Icc (0:ℝ) H) (j) :
      |(E.supportHistory ω).driver t.toNNReal j-
        (E.supportHistory ω).driver s.toNNReal j| ≤ 2*allowance j :=
    (abs_sub _ _).trans (by linarith [hξ s hs j,hξ t ht j])
  have hAlt (t : ℝ) (ht : t ∈ Icc p U) :
      v0-(∫ t in (0:ℝ)..U, Falt t)-2*allowance (.inl (wrong,alternative)) ≤
        (E.supportHistory ω).W t wrong alternative ∧
      (E.supportHistory ω).W t wrong alternative ≤
        v0+(∫ t in (0:ℝ)..U, Falt t)+2*allowance (.inl (wrong,alternative)) := by
    have hBi := hFai.mono_set (by
      rw [uIcc_of_le (hp.trans ht.1),uIcc_of_le (hp.trans hpU)]
      exact Icc_subset_Icc le_rfl ht.2)
    have hm := omission_relation_integrated_movement E ω wrong alternative Falt
      (s := 0) le_rfl (hp.trans ht.1) hBi (fun s hs ↦
        haltWrites ω (hgs hω) ⟨s,hs.1,hs.2.trans (ht.2.trans hUH)⟩ (hs.2.trans ht.2) _
          ((E.supportHistory ω).realPath s).property
          (hpstate.2.1 ⟨s,hs.1,hs.2.trans (ht.2.trans hUH)⟩).2.le)
      (hincNoise ⟨le_rfl,H.coe_nonneg⟩ ⟨hp.trans ht.1,ht.2.trans hUH⟩ _)
    change |(E.supportHistory ω).W t wrong alternative-
      (E.supportHistory ω).W 0 wrong alternative| ≤ _ at hm
    rw [hinitial.2] at hm
    have hmul := omission_integral_prefix (hp.trans ht.1) ht.2 hFai hFa
    exact ⟨by linarith [(abs_le.mp hm).1],by linarith [(abs_le.mp hm).2]⟩
  have hlinks (t : ℝ) (ht : t ∈ Icc p U) :
      lowerLink ≤ (E.supportHistory ω).W t winner winnerCue ∧
        (E.supportHistory ω).W t loser loserCue ≤ upperLink := by
    cases hc : continuing
    · have hBi : IntervalIntegrable Fcorrect volume 0 U := by simpa only [hc,ite_false,Bool.false_eq_true] using hFci
      have hFp : ∀ t ∈ Icc (0:ℝ) U, 0 ≤ Fcorrect t := by simpa only [hc,ite_false,Bool.false_eq_true] using hFc
      have hm := omission_relation_integrated_movement E ω correct cue Fcorrect
        (s := 0) le_rfl (hp.trans ht.1) (hBi.mono_set (by
          rw [uIcc_of_le (hp.trans ht.1),uIcc_of_le (hp.trans hpU)]
          exact Icc_subset_Icc le_rfl ht.2))
        (fun s hs ↦ hcorrectWrites ω (hgs hω)
          ⟨s,hs.1,hs.2.trans (ht.2.trans hUH)⟩
          (by simpa only [hc,Bool.false_eq_true,ite_false,ite_true] using hs.1)
          (hs.2.trans ht.2) _ ((E.supportHistory ω).realPath s).property
          (hpstate.2.1 ⟨s,hs.1,hs.2.trans (ht.2.trans hUH)⟩).2.le)
        (hincNoise ⟨le_rfl,H.coe_nonneg⟩ ⟨hp.trans ht.1,ht.2.trans hUH⟩ _)
      change |(E.supportHistory ω).W t correct cue-
        (E.supportHistory ω).W 0 correct cue| ≤ _ at hm
      rw [hinitial.1] at hm
      have hmul := omission_integral_prefix (hp.trans ht.1) ht.2 hBi hFp
      simp only [hc,Bool.false_eq_true,ite_false] at *
      exact ⟨by linarith [(abs_le.mp hm).1],(hAlt t ht).2.trans hpaidUpper⟩
    · have hw := omission_weakening E ω correct cue hh ha hf
        (by change 0 ≤ (E.supportHistory ω).W 0 correct cue; rw [hinitial.1]; exact hw0)
        (fun s hs ↦ (hweakening hc ω (hgs hω)
          ⟨s,hs.1,hs.2.trans (hhp.trans (hpU.trans hUH))⟩ hs.2 _
          ((E.supportHistory ω).realPath s).property
          (hpstate.2.1 ⟨s,hs.1,hs.2.trans (hhp.trans (hpU.trans hUH))⟩).2.le).2.1)
        (fun s hs ↦ by
          have hz := hweakening hc ω (hgs hω)
            ⟨s,hs.1,hs.2.trans (hhp.trans (hpU.trans hUH))⟩ hs.2 _
            ((E.supportHistory ω).realPath s).property
            (hpstate.2.1 ⟨s,hs.1,hs.2.trans (hhp.trans (hpU.trans hUH))⟩).2.le
          dsimp only at hz
          change writerForcing E.mind.β _ _
            (E.mind.drive ((E.supportHistory ω).input s correct)
              ((E.supportHistory ω).pulse s correct)
              (mindValue ((E.supportHistory ω).realPath s).val correct)) _ _ ≤ f
          rw [hz.1]
          exact hz.2.2)
        (fun s hs ↦ hξ s ⟨hs.1,hs.2.trans (hhp.trans (hpU.trans hUH))⟩ _)
      change (E.supportHistory ω).W h correct cue ≤
        (E.supportHistory ω).W 0 correct cue*Real.exp (-a*h)+
          f/a*(1-Real.exp (-a*h))+2*allowance (.inl (correct,cue)) at hw
      rw [hinitial.1] at hw
      have hBi : IntervalIntegrable Fcorrect volume h U := by simpa only [hc,ite_true] using hFci
      have hFp : ∀ t ∈ Icc h U, 0 ≤ Fcorrect t := by simpa only [hc,ite_true] using hFc
      have hm := omission_relation_integrated_movement E ω correct cue Fcorrect hh
        (hhp.trans ht.1) (hBi.mono_set (by
          rw [uIcc_of_le (hhp.trans ht.1),uIcc_of_le (hhp.trans hpU)]
          exact Icc_subset_Icc le_rfl ht.2))
        (fun s hs ↦ hcorrectWrites ω (hgs hω)
          ⟨s,hh.trans hs.1,hs.2.trans (ht.2.trans hUH)⟩
          (by simpa only [hc,Bool.false_eq_true,ite_false,ite_true] using hs.1)
          (hs.2.trans ht.2) _ ((E.supportHistory ω).realPath s).property
          (hpstate.2.1 ⟨s,hh.trans hs.1,hs.2.trans (ht.2.trans hUH)⟩).2.le)
        (hincNoise ⟨hh,hhp.trans (hpU.trans hUH)⟩ ⟨hp.trans ht.1,ht.2.trans hUH⟩ _)
      change |(E.supportHistory ω).W t correct cue-(E.supportHistory ω).W h correct cue| ≤ _ at hm
      have hmul := omission_integral_prefix (hhp.trans ht.1) ht.2 hBi hFp
      simp only [hc,ite_true] at *
      refine ⟨hpaidLower.trans (hAlt t ht).1,?_⟩
      unfold omissionContinuedUpper at hpaidUpper
      linarith [(abs_le.mp hm).2]
  have hrest (i : Fin N) : (E.supportHistory ω).x restEnd i ≤ residual := by
    apply omission_rest_from_target (E.supportHistory ω) i hr0 hrr
      (fun t ht ↦ hξ t ⟨ht.1,ht.2.trans (hrp.trans (hpU.trans hUH))⟩ _) ?_ ?_
      (htail i)
    · have hc := (abs_le.mp (hcoordsAll
        ⟨restBegin,hr0,hrr.trans (hrp.trans (hpU.trans hUH))⟩ i)).2
      have hs := hrestStart ω (hgs hω) i
      change (E.supportHistory ω).x restBegin i ≤ restStart i
      change (E.supportHistory ω).x restBegin i-_ ≤ _ at hc
      linarith
    · intro t ht
      exact hquiet ω (hgs hω) ⟨t,hr0.trans ht.1,ht.2.trans (hrp.trans (hpU.trans hUH))⟩
        ht _ ((E.supportHistory ω).realPath t).property
        (hpstate.2.1 ⟨t,hr0.trans ht.1,ht.2.trans (hrp.trans (hpU.trans hUH))⟩).2.le i
  suffices he : ∃ t ∈ Icc p U, E.supportRecord H false slot ω = (t,Sum.inl winner) by
    refine ⟨hlinks,he,?_,hrest⟩
    obtain ⟨t,_,ht⟩ := he
    rw [ht]
    exact fun he ↦ hwinlose (Sum.inl.inj he)
  have hcoords (i : Fin N) := hcoordsAll ⟨p,hp,hpU.trans hUH⟩ i
  apply omission_native_read E ω H slot winner upper startUpper
    (fun i ↦ allowance (.inr (.inl i))) valueBill hp hpU hUH (hrelease ω (hgs hω))
    (fun t ht htp i ho ↦ hearly ω (hgs hω) ⟨t,ht.1,ht.2.trans (hpU.trans hUH)⟩ htp _
      ((E.supportHistory ω).realPath t).property
      (hpstate.2.1 ⟨t,ht.1,ht.2.trans (hpU.trans hUH)⟩).2.le i ho) hout
    (fun s hs i ↦ hξ s ⟨hs.1,hs.2.trans hUH⟩ _) ?_ ?_ ?_ ?_ ?_
    hstartBelow hgap hdeadline hexclude
  · intro t ht i
    exact hvalue ω (hgs hω) ⟨t,hp.trans ht.1,ht.2.trans hUH⟩ ht _
      ((E.supportHistory ω).realPath t).property
      (hpstate.2.1 ⟨t,hp.trans ht.1,ht.2.trans hUH⟩).2.le i
  · linarith [(abs_le.mp (hcoords winner)).1,(hreadStart ω (hgs hω)).1]
  · intro i hi ho
    linarith [(abs_le.mp (hcoords i)).2,(hreadStart ω (hgs hω)).2 i hi ho]
  · intro t ht
    have hb := hreadCoefficients ω (hgs hω) ⟨t,hp.trans ht.1,ht.2.trans hUH⟩ ht _
      ((E.supportHistory ω).realPath t).property
      (hpstate.2.1 ⟨t,hp.trans ht.1,ht.2.trans hUH⟩).2.le
    exact hreadLower.trans (le_target_of_link E.mind.drift _ _ _ winner winnerCue hlo
      (hlinks t ht).1 hcueLower hb.1 hb.2.2.1 hb.2.2.2.2.1)
  · intro t ht i hi ho
    by_cases hil : i = loser
    · subst i
      have hb := hreadCoefficients ω (hgs hω) ⟨t,hp.trans ht.1,ht.2.trans hUH⟩ ht _
        ((E.supportHistory ω).realPath t).property
        (hpstate.2.1 ⟨t,hp.trans ht.1,ht.2.trans hUH⟩).2.le
      exact (target_le_of_link E.mind.drift _ _ _ loser loserCue hhi (hlinks t ht).2
        (((E.supportHistory ω).realPath t).property.1 loserCue) hb.2.1 hb.2.2.2.1 hloadLower
        hb.2.2.2.2.2).trans hreadUpper
    · exact hotherOutputs ω (hgs hω) ⟨t,hp.trans ht.1,ht.2.trans hUH⟩ ht _
        ((E.supportHistory ω).realPath t).property
        (hpstate.2.1 ⟨t,hp.trans ht.1,ht.2.trans hUH⟩).2.le i hi hil ho

end Protocol
end
end MindFormal.OmissionTests
