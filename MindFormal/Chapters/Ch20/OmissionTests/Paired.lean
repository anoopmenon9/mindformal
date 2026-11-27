import MindFormal.Chapters.Ch20.OmissionTests.PairedLaws

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! D1--D5 on one mind and pretrial state, with both original native
first records, all own-noise prices and carried neutral activity. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

set_option maxHeartbeats 1000000 in
-- The two full protocol applications share dependent experiment fields.
/-- The paired omission mechanism and probability comparison. Every
coefficient hypothesis ranges over the full physical enclosure. The common
event, learned links, carried rest bounds and native first answers are proved.
The world law permits only the known question to differ during examination
on a common action history and uses one later protocol. Each native history
keeps its own returned input; the correct label is never returned. -/
theorem omission_paired_event (E : StateExperiment Ω N n T Λ J)
    (continued : ConstructedWorld E.mind E.ground)
    (correct wrong cue alternative : Fin N)
(H : ℝ≥0)
    (hH : H ≤ E.horizon)
    (R : Bool → Ω → LearningReference E.mind.drift H)
    (stream : Bool → Set Ω)
    (allowance loading : Bool → CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Bool → Ω → ℝ → ℝ)
    {d0 L delta clearance failure : Bool → ℝ}
    (hallow : ∀ b : Bool, ∀ j, 0 < (allowance b) j)
    (hstream : ∀ b : Bool, MeasurableSet (stream b))
    (hmass : ∀ b : Bool, 1-(failure b) ≤ (omissionExperiment E continued b).ground.μ.real (stream b))
    (hstart : ∀ b : Bool, ∀ ω ∈ (stream b), ‖((omissionExperiment E continued b).start.state ω).val-((R b) ω).start.val‖ ≤ (d0 b))
    (hd0 : ∀ b : Bool, 0 ≤ (d0 b))
    (hL : ∀ b : Bool, 0 ≤ (L b))
    (hdelta : ∀ b : Bool, 0 ≤ (delta b))
    (hmismatch : ∀ b : Bool, ∀ ω ∈ (stream b), IntervalIntegrable ((mismatch b) ω) volume 0 H)
    (hbudget : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ),
      (∫ z in (0:ℝ)..(t:ℝ), (mismatch b) ω z) ≤ (delta b))
    (hdrift : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) →
      ‖assembledDrift (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
          (((omissionExperiment E continued b).supportHistory ω).pulse t) s -
        learningForcing (omissionExperiment E continued b).mind.drift H.coe_nonneg ((R b) ω).input ((R b) ω).mode ((R b) ω).path t‖ ≤
        (L b)*‖s-((R b) ω).path t‖+(mismatch b) ω t)
    (hloading : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) → ∀ j,
      ∑ k, ((omissionExperiment E continued b).mind.amplitude (s,((omissionExperiment E continued b).supportHistory ω).input t,
        ((omissionExperiment E continued b).supportHistory ω).pulse t) j k)^2 ≤ (loading b) j^2)
    (hclearance : ∀ b : Bool, 2*((d0 b)+‖(allowance b)‖+(delta b))*Real.exp (2*(L b)*H) < (clearance b))
    (hne : correct ≠ wrong)
    {h p U a f w0 v0 : ℝ}
    (Fcorrect Falt : Bool → ℝ → ℝ)
    {lowerLink upperLink : Bool → ℝ}
    (hh : 0 ≤ h)
    (hhp : h ≤ p)
    (hpU : p ≤ U)
    (hUH : U ≤ H)
    (ha : 0 < a)
    (hf : 0 ≤ f)
    (hw0 : 0 ≤ w0)
    (hFc : ∀ b : Bool, ∀ t ∈ Icc (if b then h else 0) U, 0 ≤ Fcorrect b t)
    (hFa : ∀ b : Bool, ∀ t ∈ Icc (0:ℝ) U, 0 ≤ Falt b t)
    (hFci : ∀ b : Bool, IntervalIntegrable (Fcorrect b) volume (if b then h else 0) U)
    (hFai : ∀ b : Bool, IntervalIntegrable (Falt b) volume 0 U)
    (hinit : ∀ b : Bool, ∀ ω ∈ (stream b),
      mindRelation ((omissionExperiment E continued b).start.state ω).val correct cue = w0 ∧
      mindRelation ((omissionExperiment E continued b).start.state ω).val wrong alternative = v0)
    (hweakening : ∀ b : Bool, b = true → ∀ ω ∈ (stream b),
      ∀ t : HorizonTime (H:ℝ), (t:ℝ) ≤ h →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) →
      let gain := (omissionExperiment E continued b).mind.gain (fun k j ↦ |assembledResidual (omissionExperiment E continued b).mind.drift
        (((omissionExperiment E continued b).supportHistory ω).input t) s k j|)
      let pr := (omissionExperiment E continued b).mind.presence (mindTrace s cue)
      let er := (omissionExperiment E continued b).mind.drive (((omissionExperiment E continued b).supportHistory ω).input t correct)
        (((omissionExperiment E continued b).supportHistory ω).pulse t correct) (mindValue s correct)
      er = 0 ∧ a ≤ writerLoss (omissionExperiment E continued b).mind.β gain pr (mindActivity s cue) (mindActivity s correct) ∧
        writerForcing (omissionExperiment E continued b).mind.β gain pr 0
          (∑ j ∈ Finset.univ.erase cue, mindRelation s correct j*mindActivity s j)
          (mindActivity s correct) ≤ f)
    (hcorrectWrites : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ),
      (if b then h else 0) ≤ (t:ℝ) → (t:ℝ) ≤ U →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) →
      |assembledDrift (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
        (((omissionExperiment E continued b).supportHistory ω).pulse t) s (.inl (correct,cue))| ≤ Fcorrect b t)
    (haltWrites : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ), (t:ℝ) ≤ U →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) →
      |assembledDrift (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
        (((omissionExperiment E continued b).supportHistory ω).pulse t) s (.inl (wrong,alternative))| ≤ Falt b t)
    (hlo : ∀ b : Bool, 0 ≤ (lowerLink b))
    (hhi : ∀ b : Bool, 0 ≤ (upperLink b))
    (hpaidLower : ∀ b : Bool, (lowerLink b) ≤ if b then
      v0-(∫ t in (0:ℝ)..U, Falt b t)-2*(allowance b) (.inl (wrong,alternative)) else
      w0-(∫ t in (0:ℝ)..U, Fcorrect b t)-2*(allowance b) (.inl (correct,cue)))
    (hpaidUpper : ∀ b : Bool, (if b then
      omissionContinuedUpper w0 a f h (∫ t in h..U, Fcorrect b t) ((allowance b) (.inl (correct,cue))) else
      v0+(∫ t in (0:ℝ)..U, Falt b t)+2*(allowance b) (.inl (wrong,alternative))) ≤ (upperLink b))
    (hseparation : upperLink true < lowerLink false)
    {cueLower cueUpper restLower restUpper loadLower loadUpper lower start : Bool → ℝ}
    (upper startUpper valueBill : Bool → Fin N → ℝ)
    (hcueLower : ∀ b : Bool, 0 ≤ (cueLower b))
    (hloadLower : ∀ b : Bool, 0 < (loadLower b))
    (hreadCoefficients : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ), (t:ℝ) ∈ Icc p U →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) →
      (cueLower b) ≤ mindActivity s (if b then alternative else cue) ∧ mindActivity s (if b then cue else alternative) ≤ (cueUpper b) ∧
      (restLower b) ≤ otherInput (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
        (((omissionExperiment E continued b).supportHistory ω).pulse t) s (if b then wrong else correct) (if b then alternative else cue) ∧
      otherInput (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
        (((omissionExperiment E continued b).supportHistory ω).pulse t) s (if b then correct else wrong) (if b then cue else alternative) ≤ (restUpper b) ∧
      otherLoad (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
        (((omissionExperiment E continued b).supportHistory ω).pulse t) s (if b then wrong else correct) ≤ (loadUpper b) ∧
      (loadLower b) ≤ otherLoad (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
        (((omissionExperiment E continued b).supportHistory ω).pulse t) s (if b then correct else wrong))
    (hreadLower : ∀ b : Bool, (lower b) ≤ max ((omissionExperiment E continued b).mind.transform.ψ ((lowerLink b)*(cueLower b)+(restLower b))/
      ((omissionExperiment E continued b).mind.transform.ψ ((lowerLink b)*(cueLower b)+(restLower b))+(loadUpper b))-(omissionExperiment E continued b).mind.activity.g) 0)
    (hreadUpper : ∀ b : Bool, max ((omissionExperiment E continued b).mind.transform.ψ ((upperLink b)*(cueUpper b)+(restUpper b))/
      ((omissionExperiment E continued b).mind.transform.ψ ((upperLink b)*(cueUpper b)+(restUpper b))+(loadLower b))-(omissionExperiment E continued b).mind.activity.g) 0 ≤
        (upper b) (if b then correct else wrong))
    (hotherOutputs : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ), (t:ℝ) ∈ Icc p U →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) → ∀ i, i ≠ (if b then wrong else correct) → i ≠ (if b then correct else wrong) →
      (omissionExperiment E continued b).mind.reads.outputs i = true →
      normalizedTarget (omissionExperiment E continued b).mind.activity.σ (omissionExperiment E continued b).mind.activity.g
        (assembledInputs (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
          (((omissionExperiment E continued b).supportHistory ω).pulse t) s) i ≤ (upper b) i)
    (hvalue : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ), (t:ℝ) ∈ Icc p U →
      ∀ s : MindState (Fin N) n T Λ, ∀ hs : PhysicalMindState s,
      ‖s-((R b) ω).path t‖ ≤ (clearance b) → ∀ i,
      |(omissionExperiment E continued b).mind.reads.output (physicalReadState i ⟨s,hs⟩)-mindActivity s i| ≤ (valueBill b) i)
    (hreadStart : ∀ b : Bool, ∀ ω ∈ (stream b),
      (start b)+2*((d0 b)+‖(allowance b)‖+(delta b))*Real.exp (2*(L b)*H) ≤
        mindActivity (((R b) ω).path ⟨p,hh.trans hhp,hpU.trans hUH⟩) (if b then wrong else correct) ∧
      ∀ i, i ≠ (if b then wrong else correct) → (omissionExperiment E continued b).mind.reads.outputs i = true →
        mindActivity (((R b) ω).path ⟨p,hh.trans hhp,hpU.trans hUH⟩) i+
          2*((d0 b)+‖(allowance b)‖+(delta b))*Real.exp (2*(L b)*H) ≤ (startUpper b) i)
    {restBegin restEnd residual : ℝ}
    (restStart restTarget : Bool → Fin N → ℝ)
    (hr0 : 0 ≤ restBegin)
    (hrr : restBegin ≤ restEnd)
    (hrp : restEnd ≤ p)
    (hrestStart : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ i,
      mindActivity (((R b) ω).path ⟨restBegin,hr0,hrr.trans (hrp.trans (hpU.trans hUH))⟩) i+
        2*((d0 b)+‖(allowance b)‖+(delta b))*Real.exp (2*(L b)*H) ≤ (restStart b) i)
    (hquiet : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ), (t:ℝ) ∈ Icc restBegin restEnd →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) → ∀ i,
      normalizedTarget (omissionExperiment E continued b).mind.activity.σ (omissionExperiment E continued b).mind.activity.g
        (assembledInputs (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
          (((omissionExperiment E continued b).supportHistory ω).pulse t) s) i ≤ restTarget b i)
    (htail : ∀ b : Bool, ∀ i, referenceActivity (omissionExperiment E continued b).mind.activity.ν (restTarget b i) ((restStart b) i) (restEnd-restBegin)+
      4*(allowance b) (.inr (.inl i)) ≤ residual)
    (hearly : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ), (t:ℝ) < p →
      ∀ s : MindState (Fin N) n T Λ, ∀ hs : PhysicalMindState s,
      ‖s-((R b) ω).path t‖ ≤ (clearance b) → ∀ i, (omissionExperiment E continued b).mind.reads.outputs i = true →
      (omissionExperiment E continued b).mind.reads.output (physicalReadState i ⟨s,hs⟩) < (omissionExperiment E continued b).mind.reads.actionBar)
    (hout : ∀ b : Bool, (omissionExperiment E continued b).mind.reads.outputs (if b then wrong else correct) = true)
    (hstartBelow : ∀ b : Bool, (start b) < (omissionExperiment E continued b).mind.reads.actionBar+(valueBill b) (if b then wrong else correct)+
      4*(allowance b) (.inr (.inl (if b then wrong else correct))))
    (hgap : ∀ b : Bool, (omissionExperiment E continued b).mind.reads.actionBar+(valueBill b) (if b then wrong else correct)+4*(allowance b) (.inr (.inl (if b then wrong else correct))) < (lower b))
    (hdeadline : ∀ b : Bool, passageTime (omissionExperiment E continued b).mind.activity.ν (lower b) (start b)
      ((omissionExperiment E continued b).mind.reads.actionBar+(valueBill b) (if b then wrong else correct)+4*(allowance b) (.inr (.inl (if b then wrong else correct)))) ≤ U-p)
    (hexclude : ∀ b : Bool, ∀ i, i ≠ (if b then wrong else correct) → (omissionExperiment E continued b).mind.reads.outputs i = true →
      max ((startUpper b) i) ((upper b) i)+4*(allowance b) (.inr (.inl i))+(valueBill b) i <
        (omissionExperiment E continued b).mind.reads.actionBar)
    (hknown : ∀ ω, ∀ hist : FiniteActionHistory (Fin N),
      ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H,
      strictPastInput E.world.world t hist ω correct = 0 ∧
      strictPastInput continued.world t hist ω correct = 0 ∧
      (h ≤ t → strictPastInput E.world.world t hist ω = strictPastInput continued.world t hist ω) ∧
      (t < h → ∀ i, i ≠ cue → strictPastInput E.world.world t hist ω i =
        strictPastInput continued.world t hist ω i))
    {ε : ℝ}
    (hprice : (min 1 (failure false+∑ j ∈ Finset.univ.filter (fun j ↦ loading false j ≠ 0),
      2*Real.exp (-(allowance false j^2/(2*loading false j^2*H)))))+
      (min 1 (failure true+∑ j ∈ Finset.univ.filter (fun j ↦ loading true j ≠ 0),
      2*Real.exp (-(allowance true j^2/(2*loading true j^2*H))))) ≤ ε)
    (hε : ε < 1/2) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ε ≤ E.ground.μ.real good ∧
      (∀ ω ∈ good,
        (∃ t ∈ Icc p U, (omissionExperiment E continued false).supportRecord H false 0 ω =
          (t,Sum.inl correct)) ∧
        (∃ t ∈ Icc p U, (omissionExperiment E continued true).supportRecord H false 0 ω =
          (t,Sum.inl wrong)) ∧
        (∀ i, |((omissionExperiment E continued false).supportHistory ω).x restEnd i-
          ((omissionExperiment E continued true).supportHistory ω).x restEnd i| ≤ residual) ∧
        (∀ t ∈ Icc p U,
          lowerLink false ≤ ((omissionExperiment E continued false).supportHistory ω).W t correct cue ∧
          ((omissionExperiment E continued false).supportHistory ω).W t wrong alternative ≤ upperLink false ∧
          lowerLink true ≤ ((omissionExperiment E continued true).supportHistory ω).W t wrong alternative ∧
          ((omissionExperiment E continued true).supportHistory ω).W t correct cue ≤ upperLink true ∧
          ((omissionExperiment E continued true).supportHistory ω).W t correct cue <
            ((omissionExperiment E continued false).supportHistory ω).W t correct cue) ∧
        (∀ t ∈ Icc (0:ℝ) H,
          ((omissionExperiment E continued false).supportHistory ω).input t correct = 0 ∧
          ((omissionExperiment E continued true).supportHistory ω).input t correct = 0) ∧
        (∀ hist : FiniteActionHistory (Fin N), ChronologicalHistory hist →
          ∀ t ∈ Icc (0:ℝ) H,
          (h ≤ t → strictPastInput E.world.world t hist ω = strictPastInput continued.world t hist ω) ∧
          (t < h → ∀ i, i ≠ cue → strictPastInput E.world.world t hist ω i =
            strictPastInput continued.world t hist ω i))) ∧
      (1-ε ≤ E.ground.μ.real {ω | ((omissionExperiment E continued false).supportRecord
        H false 0 ω).2 = Sum.inl correct}) ∧
      (E.ground.μ.real {ω | ((omissionExperiment E continued true).supportRecord
        H false 0 ω).2 = Sum.inl correct} ≤ ε) ∧
      (1-2*ε ≤ E.ground.μ.real {ω | ((omissionExperiment E continued false).supportRecord
        H false 0 ω).2 = Sum.inl correct}-E.ground.μ.real {ω |
        ((omissionExperiment E continued true).supportRecord H false 0 ω).2 = Sum.inl correct}) ∧
      0 < 1-2*ε := by
  classical
  let := E.ground.probability
  have heach (b : Bool) := omission_protocol_event b correct wrong cue alternative
    (omissionExperiment E continued b) H hH (R b) (stream b)
    (allowance b) (loading b) (mismatch b) (hallow b) (hstream b)
    (hmass b) (hstart b) (hd0 b) (hL b) (hdelta b)
    (hmismatch b) (hbudget b) (hdrift b) (hloading b) (hclearance b)
    hne 0 (Fcorrect b) (Falt b) hh hhp hpU
    hUH ha hf hw0 (hFc b)
    (hFa b) (hFci b) (hFai b) (hinit b) (hweakening b) (hcorrectWrites b) (haltWrites b)
    (hlo b) (hhi b) (hpaidLower b) (hpaidUpper b) (upper b)
    (startUpper b) (valueBill b) (hcueLower b) (hloadLower b) (hreadCoefficients b)
    (hreadLower b) (hreadUpper b) (hotherOutputs b) (hvalue b) (hreadStart b)
    (restStart b) (restTarget b) hr0 hrr hrp (hrestStart b)
    (hquiet b) (htail b) (fun ω _ ↦ by rw [((omissionExperiment E continued b).supportHistory ω).native H false |>.initial_release]; exact ⟨le_rfl,hh.trans (hhp.trans hpU)⟩) (hearly b) (hout b)
    (hstartBelow b) (hgap b) (hdeadline b) (hexclude b)
  choose good hgm hgs hmass hpath using heach
  let joint := good false ∩ good true
  have hjm : MeasurableSet joint := (hgm false).inter (hgm true)
  have hjmass : 1-ε ≤ E.ground.μ.real joint := by
    have hu := measureReal_union_add_inter (μ := E.ground.μ) (s := good false) (hgm true)
    have hub : E.ground.μ.real (good false ∪ good true) ≤ 1 := by
      simpa only [probReal_univ] using
        (measureReal_mono (μ := E.ground.μ) (subset_univ (good false ∪ good true)))
    have hs := hmass false
    have hc := hmass true
    change _ ≤ E.ground.μ.real (good false) at hs
    change _ ≤ E.ground.μ.real (good true) at hc
    dsimp only [joint]
    linarith
  have hstop (ω : Ω) (hω : ω ∈ joint) : ∃ t ∈ Icc p U,
      (omissionExperiment E continued false).supportRecord H false 0 ω = (t,Sum.inl correct) := by
    simpa only [Bool.false_eq_true,ite_false] using (hpath false ω hω.1).2.2.1
  have hcont (ω : Ω) (hω : ω ∈ joint) : ∃ t ∈ Icc p U,
      (omissionExperiment E continued true).supportRecord H false 0 ω = (t,Sum.inl wrong) := by
    simpa only [ite_true] using (hpath true ω hω.2).2.2.1
  have hnot (ω : Ω) (hω : ω ∈ joint) :
      ((omissionExperiment E continued true).supportRecord H false 0 ω).2 ≠ Sum.inl correct := by
    simpa only [ite_true] using (hpath true ω hω.2).2.2.2.1
  have hp := omission_native_probability (omissionExperiment E continued false)
    (omissionExperiment E continued true) rfl H correct joint hjm hjmass
    (fun ω hω ↦ by obtain ⟨t,_,he⟩ := hstop ω hω; rw [he]) hnot
  refine ⟨joint,hjm,hjmass,?_,hp.1,hp.2.1,hp.2.2,by linarith⟩
  intro ω hω
  have hs := hpath false ω hω.1
  have hc := hpath true ω hω.2
  refine ⟨hstop ω hω,hcont ω hω,?_,?_,?_,?_⟩
  · intro i
    exact omission_rest_difference _ _ i (hs.2.2.2.2 i) (hc.2.2.2.2 i)
  · intro t ht
    have hls := hs.2.1 t ht
    have hlc := hc.2.1 t ht
    simp only [Bool.false_eq_true,ite_false] at hls
    simp only [ite_true] at hlc
    exact ⟨hls.1,hls.2,hlc.1,hlc.2,lt_of_le_of_lt hlc.2 (lt_of_lt_of_le hseparation hls.1)⟩
  · intro t ht
    rw [omission_actual_input _ ω hs.1 ht.1,omission_actual_input _ ω hc.1 ht.1]
    exact ⟨(hknown ω _
      (((((omissionExperiment E continued false).supportHistory ω).toFinite t.toNNReal).coupledHistory false).property) t ht).1,
      (hknown ω _
      (((((omissionExperiment E continued true).supportHistory ω).toFinite t.toNNReal).coupledHistory false).property) t ht).2.1⟩
  · intro hist hhist t ht
    exact (hknown ω hist hhist t ht).2.2

end
end MindFormal.OmissionTests
