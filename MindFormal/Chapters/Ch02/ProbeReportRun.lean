import MindFormal.Chapters.Ch02.ProbeDetectionChance
import MindFormal.Chapters.Ch02.ProbeKernelPeak
import MindFormal.Run.PhaseInputs
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω I : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The complete letter/report transfer on the existing own-noise path.
The reference margins are numerical inequalities; all first focus, pulse,
trace, naming and report assertions are conclusions on one common event.
`I` permits arbitrary finite or infinite declared lag/preparation families. -/
theorem probe_report_bounds_on_own_noise (E : I → StateExperiment Ω N n T Λ J)
    (Ht : ℝ≥0) (B : ∀ g, OwnBox (E g) Ht) (C : ∀ g, LoadComparison (B g))
    (Q : ∀ g, OutputComparison (C g)) (hHt : ∀ g, Ht ≤ (E g).horizon)
    (later : I → Bool) (white probe name yes no : Fin N) (l : Λ)
    (hwp : white ≠ probe) (hyn : yes ≠ no)
    (A boost lag duration e0 er0 dT : I → ℝ) (R h rL rH fminus fplus : ℝ)
    (L U NL NU AL AU : I → ℝ) (d : I → ℕ → Fin N → ℝ)
    (hR : 0 ≤ R) (hh : 0 ≤ h) (hend : (Ht : ℝ)=R+h)
    (hfminus : 0 ≤ fminus) (hff : fminus ≤ fplus) (hfR : fplus ≤ R)
    (hparam : ∀ g, 0 ≤ lag g ∧ 0 < duration g ∧ 0 ≤ A g ∧ 0 ≤ boost g ∧
      0 ≤ e0 g ∧ 0 ≤ er0 g ∧ 0 ≤ dT g ∧ 0 < (E g).mind.drift.rate l)
    (hstart : ∀ g, ∀ s0 ∈ (B g).starts,
      mindActivity s0.val probe ≤ e0 g ∧ mindTrace s0.val probe l ≤ er0 g)
    (hfocusRead : ∀ g, ∀ s0 ∈ (B g).starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s.val → ∀ i,
      (E g).mind.reads.attention (physicalReadState i s)=mindActivity s.val i)
    (phaseInputs : I → ℝ → Set (Fin N → ℝ))
    (hPhaseInputs : ∀ g, ∀ ω ∈ (B g).stream, ∀ hist,
      ChronologicalHistory hist → ∀ t ∈ Icc 0 R,
      strictPastInput (E g).world.world t hist ω ∈ phaseInputs g t)
    (htargetU : ∀ g, ∀ s0 ∈ (B g).starts, ∀ s,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s →
      ∀ t ∈ Icc 0 R, ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ (B g).inputs → u ∈ phaseInputs g t →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → q probe=0 →
      normalizedTarget (E g).mind.activity.σ (E g).mind.activity.g
        (assembledInputs (E g).mind.drift u q s) probe-studyPulse (A g) (lag g) (duration g) t ≤ dT g)
    (htargetL : ∀ g, later g=true → ∀ s0 ∈ (B g).starts, ∀ s,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s →
      ∀ t ∈ Icc 0 R, ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ (B g).inputs → u ∈ phaseInputs g t →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) →
      studyPulse (A g) (lag g) (duration g) t+boost g*q probe-
      normalizedTarget (E g).mind.activity.σ (E g).mind.activity.g
        (assembledInputs (E g).mind.drift u q s) probe ≤ dT g)
    (hwhiteBefore : ∀ g, ∀ t ∈ Ico 0 fminus, ∀ i,
      (C g).reference i t+(C g).activityError i t <
        max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar)
    (hwhiteQual : ∀ g, max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar ≤
      (C g).reference white fplus-(C g).activityError white fplus)
    (hwhiteRivals : ∀ g, ∀ t ∈ Icc fminus fplus, ∀ i, i ≠ white →
      (C g).reference i t+(C g).activityError i t <
        (C g).reference white t-(C g).activityError white t)
    (hmid : ∀ g, later g=false → fplus < lag g ∧
      lag g+duration g < fminus+(E g).mind.pause true ∧
      A g*(1-Real.exp (-(E g).mind.activity.ν*duration g))*
        Real.exp (-(E g).mind.activity.ν*(fminus+(E g).mind.pause true-lag g-duration g))+
        e0 g+dT g+2*(B g).ϖx <
          max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar)
    (hlater : ∀ g, later g=true → fplus+(E g).mind.pause true ≤ L g ∧
      L g ≤ U g ∧ U g ≤ R ∧
      (∀ t ∈ Ico (fminus+(E g).mind.pause true) (L g),
        expConv (E g).mind.activity.ν 0 (studyPulse (A g) (lag g) (duration g)) t+
          e0 g+dT g+2*(B g).ϖx <
            max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar) ∧
      max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar ≤
        expConv (E g).mind.activity.ν 0 (studyPulse (A g) (lag g) (duration g)) (U g)-
          e0 g-dT g-2*(B g).ϖx ∧
      (∀ t ∈ Icc (fminus+(E g).mind.pause true) (U g), ∀ i, i ≠ probe →
        (C g).reference i t+(C g).activityError i t <
          max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar))
    (hkernelLow : ∀ g, later g=false →
      A g*probeKernel (E g).mind.activity.ν ((E g).mind.drift.rate l) (R-lag g) (duration g)+
        er0 g+e0 g+dT g+2*(B g).ϖx ≤ rL)
    (hkernelHigh : ∀ g, later g=true → ∀ f ∈ Icc (L g) (U g),
      rH ≤ A g*probeKernel (E g).mind.activity.ν ((E g).mind.drift.rate l) (R-lag g) (duration g)+
        boost g*probeKernel (E g).mind.activity.ν ((E g).mind.drift.rate l) (R-f)
          ((E g).mind.pause true)-er0 g-e0 g-dT g-2*(B g).ϖx)
    (hsep : rL < rH) (hrH : 0 ≤ rH)
    (hreportSep : ∀ g, rL+(E g).mind.drift.rate l*(B g).X*h <
      rH*Real.exp (-(E g).mind.drift.rate l*h))
    (hsupport : ∀ g, ∀ k < (C g).cells, ∀ t ∈ Ioo ((C g).cut k) ((C g).cut (k+1)),
      ∀ s0 ∈ (B g).starts, ∀ s,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s →
      (R ≤ t → if later g then rH*Real.exp (-(E g).mind.drift.rate l*(t-R)) ≤ mindTrace s probe l
        else mindTrace s probe l ≤ rL+(E g).mind.drift.rate l*(B g).X*(t-R)) →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ (B g).inputs → u ∈ (C g).cellInputs k →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs (E g).mind.drift u q s i-(C g).load k i| ≤ d g k i)
    (hname : ∀ g, 0 ≤ NL g ∧ NL g ≤ NU g ∧ NU g ≤ R ∧ (E g).mind.reads.outputs name=true)
    (hnameBefore : ∀ g, ∀ t ∈ Icc (0 : ℝ) Ht, t < NL g → ∀ j,
      (E g).mind.reads.outputs j=true → (Q g).score t j+(Q g).error t j < (E g).mind.reads.actionBar)
    (hnameQual : ∀ g, (E g).mind.reads.actionBar ≤ (Q g).score (NU g) name-(Q g).error (NU g) name)
    (hnameDom : ∀ g, ∀ t ∈ Icc (NL g) (NU g), ∀ j, j ≠ name →
      (E g).mind.reads.outputs j=true →
      (Q g).score t j+(Q g).error t j < (Q g).score t name-(Q g).error t name)
    (hanswer : ∀ g, R ≤ AL g ∧ AL g ≤ AU g ∧ AU g ≤ Ht ∧
      NU g+(E g).mind.pause false ≤ AU g ∧
      (E g).mind.reads.outputs (if later g then yes else no)=true)
    (hanswerBefore : ∀ g, ∀ t ∈ Icc (0 : ℝ) Ht, NL g+(E g).mind.pause false ≤ t →
      t < AL g → ∀ j, (E g).mind.reads.outputs j=true →
      (Q g).score t j+(Q g).refinedError (d g) t j < (E g).mind.reads.actionBar)
    (hanswerQual : ∀ g, (E g).mind.reads.actionBar ≤
      (Q g).score (AU g) (if later g then yes else no)-
        (Q g).refinedError (d g) (AU g) (if later g then yes else no))
    (hanswerDom : ∀ g, ∀ t ∈ Icc (AL g) (AU g), ∀ j, j ≠ (if later g then yes else no) →
      (E g).mind.reads.outputs j=true → (Q g).score t j+(Q g).refinedError (d g) t j <
        (Q g).score t (if later g then yes else no)-(Q g).refinedError (d g) t (if later g then yes else no))
    (hε : ∀ g, (B g).errorProbability < 1/3) :
    ∀ g, (rL < rH ∧ 0 ≤ rH ∧
      rL+(E g).mind.drift.rate l*(B g).X*h < rH*Real.exp (-(E g).mind.drift.rate l*h)) ∧
      ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ (B g).stream ∧
      1-(B g).errorProbability ≤ (E g).ground.μ.real good ∧
      (∀ ω ∈ good,
        (∃ fw ∈ Icc fminus fplus, ((((E g).supportHistory ω).native R true).search 0).event=some (fw,white)) ∧
        (later g=false → ∀ k t, ((((E g).supportHistory ω).native R true).search k).event ≠ some (t,probe)) ∧
        (later g=true → ∃ f ∈ Icc (L g) (U g),
          ((((E g).supportHistory ω).native R true).search 1).event=some (f,probe)) ∧
        (if later g then rH ≤ mindTrace (((E g).supportHistory ω).state R) probe l
          else mindTrace (((E g).supportHistory ω).state R) probe l ≤ rL) ∧
        (∃ t ∈ Icc (NL g) (NU g), (E g).supportRecord Ht false 0 ω=(t,Sum.inl name)) ∧
        (∃ t ∈ Icc (AL g) (AU g), (E g).supportRecord Ht false 1 ω=
          (t,Sum.inl (if later g then yes else no)))) ∧
      let correct := {ω | ∃ t ∈ Icc (0 : ℝ) Ht, (E g).supportRecord Ht false 0 ω=(t,Sum.inl name)}
      let hit := {ω | ∃ t ∈ Icc (0 : ℝ) Ht, (E g).supportRecord Ht false 1 ω=(t,Sum.inl yes)}
      1-(B g).errorProbability ≤ (E g).ground.μ.real correct ∧ 0 < (E g).ground.μ.real correct ∧
      (cond (E g).ground.μ correct).real goodᶜ ≤ (B g).errorProbability/(1-(B g).errorProbability) ∧
      (later g=true → 1-(B g).errorProbability/(1-(B g).errorProbability) ≤
        (cond (E g).ground.μ correct).real hit) ∧
      (later g=false → (cond (E g).ground.μ correct).real hit ≤
        (B g).errorProbability/(1-(B g).errorProbability)) := by
  intro g
  refine ⟨⟨hsep,hrH,hreportSep g⟩,?_⟩
  have := (E g).ground.probability
  obtain ⟨good,hgm,hsub,hmass,hg⟩ := (B g).event (hHt g)
  have htR : R ≤ Ht := by linarith
  have ht0H : ∀ t ∈ Icc 0 R, t ∈ Icc (0 : ℝ) Ht := fun t ht ↦ ⟨ht.1,ht.2.trans htR⟩
  have hall : ∀ ω ∈ good,
      (∃ fw ∈ Icc fminus fplus, ((((E g).supportHistory ω).native R true).search 0).event=some (fw,white)) ∧
      (later g=false → ∀ k t, ((((E g).supportHistory ω).native R true).search k).event ≠ some (t,probe)) ∧
      (later g=true → ∃ f ∈ Icc (L g) (U g), ((((E g).supportHistory ω).native R true).search 1).event=some (f,probe)) ∧
      (if later g then rH ≤ mindTrace (((E g).supportHistory ω).state R) probe l else
        mindTrace (((E g).supportHistory ω).state R) probe l ≤ rL) ∧
      (∃ t ∈ Icc (NL g) (NU g), (E g).supportRecord Ht false 0 ω=(t,Sum.inl name)) ∧
      (∃ t ∈ Icc (AL g) (AU g), (E g).supportRecord Ht false 1 ω=(t,Sum.inl (if later g then yes else no))) := by
    intro ω hω
    let G := (E g).supportHistory ω
    have hbox (t : ℝ) (ht : t ∈ Icc (0 : ℝ) Ht) := ((hg ω hω).2 t ht).1
    have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) Ht) (c) := (((hg ω hω).2 t ht).2 c).le
    have hxc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) Ht) (i : Fin N) :=
      (C g).path_error (hg ω hω).1 (hsub hω) hbox hn ht i
    have hscore (t : ℝ) (ht : t ∈ Icc (0 : ℝ) Ht) (i : Fin N) :=
      (Q g).path_score (hsub hω) ht (hbox t ht) i (hxc t ht i)
    have hread (t : ℝ) (ht : t ∈ Icc (0 : ℝ) Ht) (i : Fin N) :
        G.reads.attention (physicalReadState i (G.realPath t))=mindActivity (G.state t) i :=
      hfocusRead g _ ((B g).start_mem ω (hsub hω)) (G.realPath t) (hbox t ht) i
    have hguard (t : ℝ) (ht : t ∈ Icc (0 : ℝ) Ht) (i : Fin N) :
        G.reads.guards true (G.realPath t) i=mindActivity (G.state t) i-
          max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar :=
      activity_guard_eq G i t (hread t ht i)
    have hstart0 : G.state 0=((E g).start.state ω).val := physicalGlobal_state_zero G
    have hpx : ∀ s ∈ Icc 0 R, |G.driver s.toNNReal (.inr (.inl probe))| ≤ (B g).ϖx :=
      fun s hs ↦ (hn s (ht0H s hs) _).trans ((B g).allowance_x probe)
    have hphase (s : ℝ) (hs : s ∈ Icc 0 R) : G.input s ∈ phaseInputs g s :=
      (E g).input_mem_of_history_bound (hg ω hω).1 hs.1
        (fun hist hh ↦ hPhaseInputs g ω (hsub hω) hist hh s hs)
    have hUtarget : ∀ s ∈ Icc 0 R, G.pulse s probe=0 →
        G.target probe s-studyPulse (A g) (lag g) (duration g) s ≤ dT g := by
      intro s hs hq
      exact htargetU g _ ((B g).start_mem ω (hsub hω)) _ (hbox s (ht0H s hs)) s hs _ _
        (G.input_nonneg s) ((B g).input_mem (hg ω hω).1 (hsub hω) (ht0H s hs)) (hphase s hs) (G.pulse_mem s) hq
    obtain ⟨fw,hfw,hew⟩ := native_first_certificate ((G.native R true).search 0) white
      (by rw [(G.native R true).initial_release]; linarith) hfR
      (L := fminus) (by
        intro t h0 ht i
        rw [(G.native R true).initial_release] at h0
        have htH : t ∈ Icc (0 : ℝ) Ht := ⟨h0,by linarith⟩
        rw [hguard t htH i]
        have hb := hwhiteBefore g t ⟨h0,ht⟩ i
        have hx := (abs_le.mp (hxc t htH i)).2
        change mindActivity (G.state t) i-(C g).reference i t ≤ (C g).activityError i t at hx
        linarith)
      (by
        have htH := ht0H fplus ⟨by linarith,hfR⟩
        rw [hguard fplus htH white]
        have hx := (abs_le.mp (hxc fplus htH white)).1
        change -((C g).activityError white fplus) ≤ mindActivity (G.state fplus) white-(C g).reference white fplus at hx
        linarith [hwhiteQual g]) (by
        intro t ht i hi hqi
        have htH := ht0H t ⟨hfminus.trans ht.1,ht.2.trans hfR⟩
        rw [hguard t htH i] at hqi
        rw [hguard t htH white]
        have hxw := abs_le.mp (hxc t htH white)
        have hxi := abs_le.mp (hxc t htH i)
        change -((C g).activityError white t) ≤ mindActivity (G.state t) white-(C g).reference white t ∧
          mindActivity (G.state t) white-(C g).reference white t ≤ (C g).activityError white t at hxw
        change -((C g).activityError i t) ≤ mindActivity (G.state t) i-(C g).reference i t ∧
          mindActivity (G.state t) i-(C g).reference i t ≤ (C g).activityError i t at hxi
        have hd := hwhiteRivals g t ht i hi
        refine ⟨by linarith,?_⟩
        change G.reads.attention (physicalReadState i (G.realPath t)) <
          G.reads.attention (physicalReadState white (G.realPath t))
        rw [hread t htH i,hread t htH white]
        linarith)
    have hp := hparam g
    have hinit := hstart g _ ((B g).start_mem ω (hsub hω))
    rw [← hstart0] at hinit
    have hmidFocus : later g=false → ∀ k t, ((G.native R true).search k).event ≠ some (t,probe) := by
      intro hm
      exact probe_excluded_by_absolute_pause G white probe hwp hew hfw hp.1 hp.2.1 hp.2.2.1
        hp.2.2.2.2.1 hp.2.2.2.2.2.2.1 (fun t ht ↦ hread t (ht0H t ht) probe)
        hinit.1 hpx hUtarget (hmid g hm).2.1 (hmid g hm).2.2
    have hlateFocus : later g=true → ∃ f ∈ Icc (L g) (U g),
        ((G.native R true).search 1).event=some (f,probe) := by
      intro hl
      have hla := hlater g hl
      have hlow (s : ℝ) (hs : s ∈ Icc 0 R) :
          studyPulse (A g) (lag g) (duration g) s-G.target probe s ≤ dT g := by
        have ht := htargetL g hl _ ((B g).start_mem ω (hsub hω)) _ (hbox s (ht0H s hs)) s hs _ _
          (G.input_nonneg s) ((B g).input_mem (hg ω hω).1 (hsub hω) (ht0H s hs)) (hphase s hs) (G.pulse_mem s)
        have hbq : 0 ≤ boost g*G.pulse s probe := by
          have hq := G.pulse_mem s probe
          simp only [mem_insert_iff,mem_singleton_iff] at hq
          rcases hq with hq | hq
          · simp [hq]
          · simpa [hq] using hp.2.2.2.1
        change studyPulse (A g) (lag g) (duration g) s+boost g*G.pulse s probe-G.target probe s ≤ dT g at ht
        linarith
      have hGP : G.pause true=(E g).mind.pause true := rfl
      exact probe_later_native_focus G white probe hwp hew (by rw [hGP]; linarith [hfw.2]) hla.2.1 hla.2.2.1
        hp.2.2.2.2.1 hp.2.2.2.2.2.2.1 (fun t ht ↦ hread t (ht0H t ht) probe) hinit.1 hpx hUtarget hlow
        (fun t ht ↦ hla.2.2.2.1 t ⟨by rw [hGP] at ht; linarith [hfw.1,ht.1],ht.2⟩) hla.2.2.2.2.1 (by
          intro t ht i hi
          rw [hGP] at ht
          have hpause : 0 < (E g).mind.pause true := G.pause_pos true
          have htH := ht0H t ⟨by linarith [hfw.1,ht.1],ht.2.trans hla.2.2.1⟩
          rw [hguard t htH i]
          have hx := (abs_le.mp (hxc t htH i)).2
          change mindActivity (G.state t) i-(C g).reference i t ≤ _ at hx
          have hh := hla.2.2.2.2.2 t ⟨by linarith [hfw.1,ht.1],ht.2⟩ i hi
          linarith)
    have htr : if later g then rH ≤ mindTrace (G.state R) probe l else mindTrace (G.state R) probe l ≤ rL := by
      cases hb : later g
      · simp only [Bool.false_eq_true,↓reduceIte]
        exact (probe_unfocused_trace_upper G probe l ⟨hR,le_rfl⟩ hp.2.2.2.2.2.2.2 hp.1 hp.2.1.le
          hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hinit.1 hinit.2 hpx hUtarget (hmidFocus hb)).trans
          (hkernelLow g hb)
      · simp only [↓reduceIte]
        obtain ⟨f,hf,he⟩ := hlateFocus hb
        have htar (s : ℝ) (hs : s ∈ Icc 0 R) := htargetL g hb _ ((B g).start_mem ω (hsub hω)) _
          (hbox s (ht0H s hs)) s hs _ _ (G.input_nonneg s)
          ((B g).input_mem (hg ω hω).1 (hsub hω) (ht0H s hs)) (hphase s hs) (G.pulse_mem s)
        have hbnd := probe_focused_trace_lower G probe l ⟨hR,le_rfl⟩ hp.2.2.2.2.2.2.2 hp.1 hp.2.1.le
          hp.2.2.2.1 hp.2.2.2.2.2.2.1 he hpx htar
        change A g*probeKernel (E g).mind.activity.ν ((E g).mind.drift.rate l) (R-lag g) (duration g)+
          boost g*probeKernel (E g).mind.activity.ν ((E g).mind.drift.rate l) (R-f) ((E g).mind.pause true)-
          dT g-2*(B g).ϖx ≤ mindTrace (G.state R) probe l at hbnd
        linarith [hkernelHigh g hb f hf,hp.2.2.2.2.1,hp.2.2.2.2.2.1]
    have htrWindow (t : ℝ) (ht : t ∈ Icc R (Ht : ℝ)) :
        if later g then rH*Real.exp (-G.data.rate l*(t-R)) ≤ mindTrace (G.state t) probe l
        else mindTrace (G.state t) probe l ≤ rL+G.data.rate l*(B g).X*(t-R) := by
      have hw := physical_trace_window G probe l hR ht.1
        (fun s hs ↦ (hbox s ⟨hR.trans hs.1,hs.2.trans ht.2⟩).1 probe |>.2)
      cases hb : later g <;> simp only [hb,↓reduceIte,Bool.false_eq_true] at htr ⊢
      · linarith [hw.2]
      · exact (mul_le_mul_of_nonneg_right htr (Real.exp_pos _).le).trans hw.1
    have hrefined (t : ℝ) (ht : t ∈ Icc (0 : ℝ) Ht) (i : Fin N) := (C g).path_error_of_support (d g) (hsub hω) (by
      intro k hk s hs i
      have hsH : s ∈ Icc (0 : ℝ) Ht :=
        ⟨((C g).first ▸ (C g).ordered (Nat.zero_le k)).trans hs.1.le,
          hs.2.le.trans ((C g).last ▸ (C g).ordered (Nat.succ_le_of_lt hk))⟩
      exact hsupport g k hk s hs _ ((B g).start_mem ω (hsub hω)) _ (hbox s hsH)
        (fun hrs ↦ htrWindow s ⟨hrs,hsH.2⟩) _ _ (G.input_nonneg s)
        ((B g).input_mem (hg ω hω).1 (hsub hω) hsH)
        ((C g).input_cell_mem (hg ω hω).1 (hsub hω) hk hs) (G.pulse_mem s) i) hn ht i
    have hrefinedScore (t : ℝ) (ht : t ∈ Icc (0 : ℝ) Ht) (i : Fin N) :=
      (Q g).path_score (hsub hω) ht (hbox t ht) i (hrefined t ht i)
    have hna := hname g
    obtain ⟨tn,htn,hen⟩ := (Q g).window (k := 0) name hscore hna.1 hna.2.1
      (by rw [(G.native Ht false).initial_release])
      (by rw [(G.native Ht false).initial_release]; linarith [hna.1,hna.2.1]) (hna.2.2.1.trans htR) hna.2.2.2
      (fun t ht _ htn j hj ↦ hnameBefore g t ht htn j hj) (hnameQual g)
      (fun t ht _ j hj hout ↦ hnameDom g t ht j hj hout)
    have hnevt := ((E g).support_record_event_iff Ht false 0 ω tn name).mp hen
    have hrelease : (G.native Ht false).release 1=tn+G.pause false :=
      (G.native Ht false).next_release 0 tn name hnevt
    have ha := hanswer g
    have hGP : G.pause false=(E g).mind.pause false := rfl
    have hpause : 0 < G.pause false := G.pause_pos false
    obtain ⟨ta,hta,hea⟩ := (Q g).window_of_error ((Q g).refinedError (d g)) (if later g then yes else no)
      hrefinedScore (hR.trans ha.1) ha.2.1 (by rw [hrelease]; linarith [htn.1,hna.1])
      (by rw [hrelease,hGP]; linarith [htn.2,ha.2.2.2.1]) ha.2.2.1 ha.2.2.2.2
      (fun t ht hrt htl j hj ↦ hanswerBefore g t ht (by rw [hrelease,hGP] at hrt; linarith [htn.1]) htl j hj)
      (hanswerQual g) (fun t ht _ j hj hout ↦ hanswerDom g t ht j hj hout)
    exact ⟨⟨fw,hfw,hew⟩,hmidFocus,hlateFocus,htr,⟨tn,htn,hen⟩,⟨ta,hta,hea⟩⟩
  refine ⟨good,hgm,hsub,hmass,hall,?_⟩
  apply probe_conditional_detection (E g).ground.μ good _ _ hgm
    (OutputComparison.window_measurable 0 name 0 Ht)
    (OutputComparison.window_measurable 1 yes 0 Ht) (by linarith [hε g]) hmass
  · intro ω hω
    obtain ⟨t,ht,he⟩ := (hall ω hω).2.2.2.2.1
    exact ⟨t,⟨(hname g).1.trans ht.1,ht.2.trans ((hname g).2.2.1.trans htR)⟩,he⟩
  · intro ω hω
    obtain ⟨t,ht,he⟩ := (hall ω hω).2.2.2.2.2
    change (E g).supportRecord Ht false 1 ω=(t,Sum.inl (if later g then yes else no)) at he
    cases hb : later g
    · rw [hb] at he
      simp only [Bool.false_eq_true,↓reduceIte] at he
      simp only [Bool.false_eq_true,iff_false]
      rintro ⟨s,_,hs⟩
      have hh := congrArg Prod.snd (hs.symm.trans he)
      exact hyn (Sum.inl.inj hh)
    · rw [hb] at he
      simp only [↓reduceIte] at he
      simp only [iff_true]
      exact ⟨t,⟨hR.trans ((hanswer g).1.trans ht.1),ht.2.trans (hanswer g).2.2.1⟩,he⟩

/-- The complete (17.2)--(17.5) conclusion. The rectangle's explicit
D4 kernel, its unique peak (including equal rates), every native focus and
report, and the strict difference of correctly named detection chances
are all conclusions; the family of experiments and lags is arbitrary. -/
theorem probe_report_on_own_noise
    (E : I → StateExperiment Ω N n T Λ J)
    (Ht : ℝ≥0) (B : ∀ g, OwnBox (E g) Ht) (C : ∀ g, LoadComparison (B g))
    (Q : ∀ g, OutputComparison (C g)) (hHt : ∀ g, Ht ≤ (E g).horizon)
    (later : I → Bool) (white probe name yes no : Fin N) (l : Λ)
    (hwp : white ≠ probe) (hyn : yes ≠ no)
    (A boost lag duration e0 er0 dT : I → ℝ) (R h rL rH fminus fplus : ℝ)
    (L U NL NU AL AU : I → ℝ) (d : I → ℕ → Fin N → ℝ)
    (hR : 0 ≤ R) (hh : 0 ≤ h) (hend : (Ht : ℝ)=R+h)
    (hfminus : 0 ≤ fminus) (hff : fminus ≤ fplus) (hfR : fplus ≤ R)
    (hparam : ∀ g, 0 ≤ lag g ∧ 0 < duration g ∧ 0 ≤ A g ∧ 0 ≤ boost g ∧
      0 ≤ e0 g ∧ 0 ≤ er0 g ∧ 0 ≤ dT g ∧ 0 < (E g).mind.drift.rate l)
    (hstart : ∀ g, ∀ s0 ∈ (B g).starts,
      mindActivity s0.val probe ≤ e0 g ∧ mindTrace s0.val probe l ≤ er0 g)
    (hfocusRead : ∀ g, ∀ s0 ∈ (B g).starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s.val → ∀ i,
      (E g).mind.reads.attention (physicalReadState i s)=mindActivity s.val i)
    (phaseInputs : I → ℝ → Set (Fin N → ℝ))
    (hPhaseInputs : ∀ g, ∀ ω ∈ (B g).stream, ∀ hist,
      ChronologicalHistory hist → ∀ t ∈ Icc 0 R,
      strictPastInput (E g).world.world t hist ω ∈ phaseInputs g t)
    (htargetU : ∀ g, ∀ s0 ∈ (B g).starts, ∀ s,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s →
      ∀ t ∈ Icc 0 R, ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ (B g).inputs → u ∈ phaseInputs g t →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → q probe=0 →
      normalizedTarget (E g).mind.activity.σ (E g).mind.activity.g
        (assembledInputs (E g).mind.drift u q s) probe-studyPulse (A g) (lag g) (duration g) t ≤ dT g)
    (htargetL : ∀ g, later g=true → ∀ s0 ∈ (B g).starts, ∀ s,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s →
      ∀ t ∈ Icc 0 R, ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ (B g).inputs → u ∈ phaseInputs g t →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) →
      studyPulse (A g) (lag g) (duration g) t+boost g*q probe-
      normalizedTarget (E g).mind.activity.σ (E g).mind.activity.g
        (assembledInputs (E g).mind.drift u q s) probe ≤ dT g)
    (hwhiteBefore : ∀ g, ∀ t ∈ Ico 0 fminus, ∀ i,
      (C g).reference i t+(C g).activityError i t <
        max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar)
    (hwhiteQual : ∀ g, max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar ≤
      (C g).reference white fplus-(C g).activityError white fplus)
    (hwhiteRivals : ∀ g, ∀ t ∈ Icc fminus fplus, ∀ i, i ≠ white →
      (C g).reference i t+(C g).activityError i t <
        (C g).reference white t-(C g).activityError white t)
    (hmid : ∀ g, later g=false → fplus < lag g ∧
      lag g+duration g < fminus+(E g).mind.pause true ∧
      A g*(1-Real.exp (-(E g).mind.activity.ν*duration g))*
        Real.exp (-(E g).mind.activity.ν*(fminus+(E g).mind.pause true-lag g-duration g))+
        e0 g+dT g+2*(B g).ϖx <
          max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar)
    (hlater : ∀ g, later g=true → fplus+(E g).mind.pause true ≤ L g ∧
      L g ≤ U g ∧ U g ≤ R ∧
      (∀ t ∈ Ico (fminus+(E g).mind.pause true) (L g),
        expConv (E g).mind.activity.ν 0 (studyPulse (A g) (lag g) (duration g)) t+
          e0 g+dT g+2*(B g).ϖx <
            max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar) ∧
      max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar ≤
        expConv (E g).mind.activity.ν 0 (studyPulse (A g) (lag g) (duration g)) (U g)-
          e0 g-dT g-2*(B g).ϖx ∧
      (∀ t ∈ Icc (fminus+(E g).mind.pause true) (U g), ∀ i, i ≠ probe →
        (C g).reference i t+(C g).activityError i t <
          max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar))
    (hkernelLow : ∀ g, later g=false →
      A g*probeKernel (E g).mind.activity.ν ((E g).mind.drift.rate l) (R-lag g) (duration g)+
        er0 g+e0 g+dT g+2*(B g).ϖx ≤ rL)
    (hkernelHigh : ∀ g, later g=true → ∀ f ∈ Icc (L g) (U g),
      rH ≤ A g*probeKernel (E g).mind.activity.ν ((E g).mind.drift.rate l) (R-lag g) (duration g)+
        boost g*probeKernel (E g).mind.activity.ν ((E g).mind.drift.rate l) (R-f)
          ((E g).mind.pause true)-er0 g-e0 g-dT g-2*(B g).ϖx)
    (hsep : rL < rH) (hrH : 0 ≤ rH)
    (hreportSep : ∀ g, rL+(E g).mind.drift.rate l*(B g).X*h <
      rH*Real.exp (-(E g).mind.drift.rate l*h))
    (hsupport : ∀ g, ∀ k < (C g).cells, ∀ t ∈ Ioo ((C g).cut k) ((C g).cut (k+1)),
      ∀ s0 ∈ (B g).starts, ∀ s,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s →
      (R ≤ t → if later g then rH*Real.exp (-(E g).mind.drift.rate l*(t-R)) ≤ mindTrace s probe l
        else mindTrace s probe l ≤ rL+(E g).mind.drift.rate l*(B g).X*(t-R)) →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ (B g).inputs → u ∈ (C g).cellInputs k →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs (E g).mind.drift u q s i-(C g).load k i| ≤ d g k i)
    (hname : ∀ g, 0 ≤ NL g ∧ NL g ≤ NU g ∧ NU g ≤ R ∧ (E g).mind.reads.outputs name=true)
    (hnameBefore : ∀ g, ∀ t ∈ Icc (0 : ℝ) Ht, t < NL g → ∀ j,
      (E g).mind.reads.outputs j=true → (Q g).score t j+(Q g).error t j < (E g).mind.reads.actionBar)
    (hnameQual : ∀ g, (E g).mind.reads.actionBar ≤ (Q g).score (NU g) name-(Q g).error (NU g) name)
    (hnameDom : ∀ g, ∀ t ∈ Icc (NL g) (NU g), ∀ j, j ≠ name →
      (E g).mind.reads.outputs j=true →
      (Q g).score t j+(Q g).error t j < (Q g).score t name-(Q g).error t name)
    (hanswer : ∀ g, R ≤ AL g ∧ AL g ≤ AU g ∧ AU g ≤ Ht ∧
      NU g+(E g).mind.pause false ≤ AU g ∧
      (E g).mind.reads.outputs (if later g then yes else no)=true)
    (hanswerBefore : ∀ g, ∀ t ∈ Icc (0 : ℝ) Ht, NL g+(E g).mind.pause false ≤ t →
      t < AL g → ∀ j, (E g).mind.reads.outputs j=true →
      (Q g).score t j+(Q g).refinedError (d g) t j < (E g).mind.reads.actionBar)
    (hanswerQual : ∀ g, (E g).mind.reads.actionBar ≤
      (Q g).score (AU g) (if later g then yes else no)-
        (Q g).refinedError (d g) (AU g) (if later g then yes else no))
    (hanswerDom : ∀ g, ∀ t ∈ Icc (AL g) (AU g), ∀ j, j ≠ (if later g then yes else no) →
      (E g).mind.reads.outputs j=true → (Q g).score t j+(Q g).refinedError (d g) t j <
        (Q g).score t (if later g then yes else no)-(Q g).refinedError (d g) t (if later g then yes else no))
    (hε : ∀ g, (B g).errorProbability < 1/3) :
    (∀ (ν lam A a d t : ℝ), 0 < ν → 0 ≤ a → 0 ≤ d → 0 ≤ t →
      expConv lam 0 (expConv ν 0 (studyPulse A a d)) t=A*probeKernel ν lam (t-a) d) ∧
    (∀ (ν lam d : ℝ), 0 < ν → 0 < lam → 0 < d →
      d < probePeak ν lam d ∧
      StrictMonoOn (fun t ↦ probeKernel ν lam t d) (Icc 0 (probePeak ν lam d)) ∧
      StrictAntiOn (fun t ↦ probeKernel ν lam t d) (Ici (probePeak ν lam d))) ∧
    (∀ g, (rL < rH ∧ 0 ≤ rH ∧
      rL+(E g).mind.drift.rate l*(B g).X*h < rH*Real.exp (-(E g).mind.drift.rate l*h)) ∧
      ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ (B g).stream ∧
      1-(B g).errorProbability ≤ (E g).ground.μ.real good ∧
      (∀ ω ∈ good,
        (∃ fw ∈ Icc fminus fplus, ((((E g).supportHistory ω).native R true).search 0).event=some (fw,white)) ∧
        (later g=false → ∀ k t, ((((E g).supportHistory ω).native R true).search k).event ≠ some (t,probe)) ∧
        (later g=true → ∃ f ∈ Icc (L g) (U g),
          ((((E g).supportHistory ω).native R true).search 1).event=some (f,probe)) ∧
        (if later g then rH ≤ mindTrace (((E g).supportHistory ω).state R) probe l
          else mindTrace (((E g).supportHistory ω).state R) probe l ≤ rL) ∧
        (∃ t ∈ Icc (NL g) (NU g), (E g).supportRecord Ht false 0 ω=(t,Sum.inl name)) ∧
        (∃ t ∈ Icc (AL g) (AU g), (E g).supportRecord Ht false 1 ω=
          (t,Sum.inl (if later g then yes else no)))) ∧
      let correct := {ω | ∃ t ∈ Icc (0 : ℝ) Ht, (E g).supportRecord Ht false 0 ω=(t,Sum.inl name)}
      let hit := {ω | ∃ t ∈ Icc (0 : ℝ) Ht, (E g).supportRecord Ht false 1 ω=(t,Sum.inl yes)}
      1-(B g).errorProbability ≤ (E g).ground.μ.real correct ∧ 0 < (E g).ground.μ.real correct ∧
      (cond (E g).ground.μ correct).real goodᶜ ≤ (B g).errorProbability/(1-(B g).errorProbability) ∧
      (later g=true → 1-(B g).errorProbability/(1-(B g).errorProbability) ≤
        (cond (E g).ground.μ correct).real hit) ∧
      (later g=false → (cond (E g).ground.μ correct).real hit ≤
        (B g).errorProbability/(1-(B g).errorProbability))) ∧
    ∀ gL gH, later gL=false → later gH=true →
      (cond (E gL).ground.μ {ω | ∃ t ∈ Icc (0 : ℝ) Ht,
          (E gL).supportRecord Ht false 0 ω=(t,Sum.inl name)}).real
        {ω | ∃ t ∈ Icc (0 : ℝ) Ht, (E gL).supportRecord Ht false 1 ω=(t,Sum.inl yes)} <
      (cond (E gH).ground.μ {ω | ∃ t ∈ Icc (0 : ℝ) Ht,
          (E gH).supportRecord Ht false 0 ω=(t,Sum.inl name)}).real
        {ω | ∃ t ∈ Icc (0 : ℝ) Ht, (E gH).supportRecord Ht false 1 ω=(t,Sum.inl yes)} := by
  have hb := probe_report_bounds_on_own_noise
    (E := E) (Ht := Ht) (B := B) (C := C)
    (Q := Q) (hHt := hHt) (later := later) (white := white)
    (probe := probe) (name := name) (yes := yes) (no := no)
    (l := l) (hwp := hwp) (hyn := hyn) (A := A)
    (boost := boost) (lag := lag) (duration := duration) (e0 := e0)
    (er0 := er0) (dT := dT) (R := R) (h := h)
    (rL := rL) (rH := rH) (fminus := fminus) (fplus := fplus)
    (L := L) (U := U) (NL := NL) (NU := NU)
    (AL := AL) (AU := AU) (d := d) (hR := hR)
    (hh := hh) (hend := hend) (hfminus := hfminus) (hff := hff)
    (hfR := hfR) (hparam := hparam) (hstart := hstart) (hfocusRead := hfocusRead)
    (phaseInputs := phaseInputs) (hPhaseInputs := hPhaseInputs) (htargetU := htargetU) (htargetL := htargetL)
    (hwhiteBefore := hwhiteBefore) (hwhiteQual := hwhiteQual) (hwhiteRivals := hwhiteRivals) (hmid := hmid)
    (hlater := hlater) (hkernelLow := hkernelLow) (hkernelHigh := hkernelHigh) (hsep := hsep)
    (hrH := hrH) (hreportSep := hreportSep) (hsupport := hsupport) (hname := hname)
    (hnameBefore := hnameBefore) (hnameQual := hnameQual) (hnameDom := hnameDom) (hanswer := hanswer)
    (hanswerBefore := hanswerBefore) (hanswerQual := hanswerQual) (hanswerDom := hanswerDom) (hε := hε)
  refine ⟨?_,?_,hb,?_⟩
  · intro ν lam amp onset width time hν ha hd ht
    exact probe_rectangle_trace hν ha hd ht
  · intro ν lam width hν hlam hd
    exact probeKernel_single_maximum hν hlam hd
  · intro gL gH hlaterL hlaterH
    obtain ⟨_,_,_,_,_,_,hL⟩ := hb gL
    obtain ⟨_,_,_,_,_,_,hH⟩ := hb gH
    have hε0 (g : I) : 0 ≤ (B g).errorProbability := by
      obtain ⟨_,good,_,_,hm,_⟩ := hb g
      have := (E g).ground.probability
      have hu : (E g).ground.μ.real good ≤ 1 := by simp
      linarith
    exact probe_conditional_gap (hε0 gL) (hε0 gH) (hε gL) (hε gH)
      (hL.2.2.2.2 hlaterL) (hH.2.2.2.1 hlaterH)

end
end MindFormal.StateExperiment
