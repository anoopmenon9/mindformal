import MindFormal.Chapters.Ch11.PendingObservation
import MindFormal.Chapters.Ch11.PendingTiming
import MindFormal.Tools.FiniteLogTimes
import MindFormal.Chapters.Ch08.MediumRace
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory DescribedChoice
open scoped NNReal BigOperators

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
  (E : I → StateExperiment Ω N n T Λ J)
  (μ : Measure Ω) [IsProbabilityMeasure μ] (hground : ∀ ι,(E ι).ground.μ=μ)

variable (M : I → ℕ)
    (stream : I → Set Ω)
    (hstream : ∀ ι : I,MeasurableSet (stream ι))
    (H range : I → ℕ → ℝ≥0)
    (hH : ∀ ι : I,∀ k < (M ι),0 < (H ι) k)
    (hrange : ∀ ι : I,∀ k < (M ι),0 < (range ι) k)
    {dr : I → MindDriftData (Fin N) n T Λ}
    (R : ∀ ι : I,∀ k,Ω → LearningReference (dr ι) ((H ι) k))
    (lo hi : ∀ ι : I,∀ k,HorizonTime ((H ι) k : ℝ))
    (policy : I → Ω → (k : ℕ) → (Fin k → ActionSlot (Fin N)) → Set (Fin N))
    (a : I → ℕ → Ω → Fin N)
    (K : I → ℕ → Ω → Set (PhysicalState N n T Λ))
    (d0 b L Δ room Lg Lf : I → ℕ → ℝ)
    (hd0 : ∀ ι : I,∀ k < (M ι),0 ≤ (d0 ι) k)
    (hb : ∀ ι : I,∀ k < (M ι),0 < (b ι) k)
    (hL : ∀ ι : I,∀ k < (M ι),0 ≤ (L ι) k)
    (hΔ : ∀ ι : I,∀ k < (M ι),0 ≤ (Δ ι) k)
    (hLg : ∀ ι : I,∀ k < (M ι),0 ≤ (Lg ι) k)
    (hLf : ∀ ι : I,∀ k < (M ι),0 ≤ (Lf ι) k)
    (hroom : ∀ ι : I,∀ k < (M ι),2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k) < (room ι) k)
    (hcalendar : ∀ ι : I,∀ k < (M ι),(∑ j ∈ Finset.range k,(H ι) j)+(H ι) k ≤ (E ι).horizon)
    (hlo : ∀ ι : I,∀ k < (M ι),queryPause (E ι) k ≤ (lo ι) k)
    (hlh : ∀ ι : I,∀ k < (M ι),(lo ι) k ≤ (hi ι) k)
    (hzero : ∀ ι : I,∀ ω ∈ (stream ι),(E ι).start.state ω ∈ (K ι) 0 ω)
    (henter : ∀ ι : I,∀ k < (M ι),∀ ω ∈ (stream ι),∀ z ∈ (K ι) k ω,‖z.val-((R ι) k ω).start.val‖ ≤ (d0 ι) k)
    (hcarry : ∀ ι : I,∀ k,k+1 < (M ι) → ∀ ω ∈ (stream ι),∀ t : HorizonTime ((H ι) k : ℝ),
      t ∈ Icc ((lo ι) k) ((hi ι) k) → ∀ z : PhysicalState N n T Λ,
      ‖z.val-((R ι) k ω).path t‖ ≤ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k) → z ∈ (K ι) (k+1) ω)
    (m : I → ℕ → Ω → ℝ → ℝ)
    (G : I → ℕ → CoordinateIndex (Fin N) n T Λ → ℝ)


variable (hm : ∀ ι : I,∀ k < (M ι),∀ ω ∈ ((fun ι k ↦ stream ι ∩ {ω | ∀ j < k,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι j ω}) ι) k,IntervalIntegrable ((m ι) k ω) volume 0 ((H ι) k))

variable (hbudget : ∀ ι : I,∀ k < (M ι),∀ ω ∈ ((fun ι k ↦ stream ι ∩ {ω | ∀ j < k,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι j ω}) ι) k,∀ t : HorizonTime ((H ι) k : ℝ),
      (((queryCutValue (E ι) k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ (E ι).nativePrompt k 0 ω →
        (∫ s in (0 : ℝ)..(t : ℝ),(m ι) k ω s) ≤ (Δ ι) k)

variable (hcap : ∀ ι : I,∀ k < (M ι),∀ ω ∈ ((fun ι k ↦ stream ι ∩ {ω | ∀ j < k,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι j ω}) ι) k,∀ s ∈ Ioc (0 : ℝ≥0) (E ι).horizon,
      queryCut (E ι) k ω < s → (s : WithTop ℝ≥0) ≤ queryCut (E ι) k ω+(H ι) k →
      (s : WithTop ℝ≥0) ≤ (E ι).nativePrompt k 0 ω →
      ∀ x : PhysicalState N n T Λ,
      ‖x.val-(((E ι).supportHistory ω).path (queryCutValue (E ι) k ω)).val‖ ≤ (range ι) k → ∀ i,
      ∑ j,((E ι).mind.amplitude
        (x.val,((E ι).supportHistory ω).input s,((E ι).supportHistory ω).pulse s) i j)^2 ≤ ((G ι) k i)^2)

variable (hlocal : ∀ ι : I,∀ k < (M ι),∀ ω ∈ ((fun ι k ↦ stream ι ∩ {ω | ∀ j < k,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι j ω}) ι) k,∀ t : HorizonTime ((H ι) k : ℝ),
      (((queryCutValue (E ι) k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ (E ι).nativePrompt k 0 ω →
      ∀ z : MindState (Fin N) n T Λ,PhysicalMindState z → ‖z-((R ι) k ω).path t‖ ≤ (room ι) k →
      ‖assembledDrift ((E ι).supportHistory ω).data
        (((E ι).supportHistory ω).input ((queryCutValue (E ι) k ω : ℝ)+t))
        (((E ι).supportHistory ω).pulse ((queryCutValue (E ι) k ω : ℝ)+t)) z-
        learningForcing (dr ι) ((H ι) k).coe_nonneg ((R ι) k ω).input ((R ι) k ω).mode ((R ι) k ω).path t‖ ≤
        (L ι) k*‖z-((R ι) k ω).path t‖+(m ι) k ω t)

variable (hgeometry : ∀ ι : I,∀ k < (M ι),∀ ω ∈ ((fun ι k ↦ stream ι ∩ {ω | ∀ j < k,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι j ω}) ι) k,∀ t : HorizonTime ((H ι) k : ℝ),
      (((queryCutValue (E ι) k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ (E ι).nativePrompt k 0 ω →
        (room ι) k+‖((R ι) k ω).path t-((R ι) k ω).start.val‖+(d0 ι) k < (range ι) k)

variable (hguard : ∀ ι : I,∀ k < (M ι),∀ ω ∈ ((fun ι k ↦ stream ι ∩ {ω | ∀ j < k,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι j ω}) ι) k,∀ t : HorizonTime ((H ι) k : ℝ),
      ∀ z : PhysicalState N n T Λ,‖z.val-((R ι) k ω).path t‖ ≤ (room ι) k → ∀ i,
      |((E ι).supportHistory ω).reads.guards false z i-
        ((E ι).supportHistory ω).reads.guards false (((R ι) k ω).realPath t) i| ≤
        (Lg ι) k*‖z.val-((R ι) k ω).path t‖)

variable (hscore : ∀ ι : I,∀ k < (M ι),∀ ω ∈ ((fun ι k ↦ stream ι ∩ {ω | ∀ j < k,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι j ω}) ι) k,∀ t : HorizonTime ((H ι) k : ℝ),
      ∀ z : PhysicalState N n T Λ,‖z.val-((R ι) k ω).path t‖ ≤ (room ι) k → ∀ i,
      |((E ι).supportHistory ω).reads.scores false z i-
        ((E ι).supportHistory ω).reads.scores false (((R ι) k ω).realPath t) i| ≤
        (Lf ι) k*‖z.val-((R ι) k ω).path t‖)

variable (hbefore : ∀ ι : I,∀ k < (M ι),∀ ω ∈ ((fun ι k ↦ stream ι ∩ {ω | ∀ j < k,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι j ω}) ι) k,∀ t : HorizonTime ((H ι) k : ℝ),
      queryPause (E ι) k ≤ t → t < (lo ι) k → ∀ i,
      ((E ι).supportHistory ω).reads.guards false (((R ι) k ω).realPath t) i < -((Lg ι) k*((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) k))

variable (hready : ∀ ι : I,∀ k < (M ι),∀ ω ∈ ((fun ι k ↦ stream ι ∩ {ω | ∀ j < k,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι j ω}) ι) k,
      (Lg ι) k*((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) k ≤ ((E ι).supportHistory ω).reads.guards false (((R ι) k ω).realPath ((hi ι) k)) ((a ι) k ω))

variable (houtside : ∀ ι : I,∀ k < (M ι),∀ ω ∈ ((fun ι k ↦ stream ι ∩ {ω | ∀ j < k,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι j ω}) ι) k,∀ t : HorizonTime ((H ι) k : ℝ),t ∈ Icc ((lo ι) k) ((hi ι) k) →
      ∀ i,i ∉ (policy ι) ω k (fun j ↦ (E ι).supportRecord (E ι).horizon false j ω) →
      -((Lg ι) k*((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) k) ≤ ((E ι).supportHistory ω).reads.guards false (((R ι) k ω).realPath t) i →
      ∃ w,(Lg ι) k*((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) k ≤ ((E ι).supportHistory ω).reads.guards false (((R ι) k ω).realPath t) w ∧
        ((E ι).supportHistory ω).reads.scores false (((R ι) k ω).realPath t) i+2*((Lf ι) k*((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) k) <
          ((E ι).supportHistory ω).reads.scores false (((R ι) k ω).realPath t) w)

variable (observe : ∀ ι,(Fin (M ι) → ActionSlot (Fin N)) → Bool) (reference : I → Ω → Bool)
  (hclassify : ∀ ι,∀ ω ∈ stream ι,∀ word : Fin (M ι) → ActionSlot (Fin N),
    (∀ k : Fin (M ι),∃ i ∈ policy ι ω k
      (fun j ↦ word ⟨j,(j.isLt.trans k.isLt)⟩),(word k).2=Sum.inl i) →
    observe ι word=reference ι ω)
  (hob : ∀ ι,Measurable (observe ι)) (href : ∀ ι,Measurable (reference ι))

include hground hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside in
/-- All original native phase records and full-state carries share one
finite family event, with one sum over participants, arms, phases and rows.
The completion clocks telescope every refractory and returned phase. -/
theorem pending_family_records :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (∑ ι,(fun ι ↦ min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι),∑ i,conditionalRowPrice (b ι k) (G ι k i) (H ι k))) ι) ≤ μ.real good ∧
      ∀ ω ∈ good,∀ ι,(∀ k < M ι,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι k ω) ∧
        (queryCutValue (E ι) (M ι) ω : ℝ) ∈ Icc ((fun ι ↦ ∑ k ∈ Finset.range (M ι),(lo ι k : ℝ)) ι) ((fun ι ↦ ∑ k ∈ Finset.range (M ι),(hi ι k : ℝ)) ι) := by
  classical
  have hsingle : ∀ ι,∃ good : Set Ω,MeasurableSet good ∧ good ⊆ stream ι ∧
      1-(fun ι ↦ min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι),∑ i,conditionalRowPrice (b ι k) (G ι k i) (H ι k))) ι ≤ μ.real good ∧ ∀ ω ∈ good,∀ k < M ι,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι k ω := by
    intro ι
    have hs := (E ι).pending_policy (M ι) (stream ι) (hstream ι) (H ι) (range ι) (hH ι) (hrange ι) (R ι) (lo ι) (hi ι) (policy ι) (a ι) (K ι) (d0 ι) (b ι) (L ι) (Δ ι) (room ι) (Lg ι) (Lf ι) (hd0 ι) (hb ι) (hL ι) (hΔ ι) (hLg ι) (hLf ι) (hroom ι) (hcalendar ι) (hlo ι) (hlh ι) (hzero ι) (henter ι) (hcarry ι) (m ι) (G ι) (hm ι) (hbudget ι) (hcap ι) (hlocal ι) (hgeometry ι) (hguard ι) (hscore ι) (hbefore ι) (hready ι) (houtside ι)
    simpa only [hground ι] using hs
  choose good hgm hgs hgp hg using hsingle
  have hb : ∀ ι,μ.real (good ι)ᶜ ≤ (fun ι ↦ min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι),∑ i,conditionalRowPrice (b ι k) (G ι k i) (H ι k))) ι := by
    intro ι
    have hh := probReal_add_probReal_compl (μ := μ) (hgm ι)
    linarith [hgp ι]
  obtain ⟨joint,hjm,_,hj,hjp⟩ := finite_certificate_event μ univ MeasurableSet.univ
    (ε := 0) (by simp) (fun ι ↦ (good ι)ᶜ) (fun ι ↦ min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι),∑ i,conditionalRowPrice (b ι k) (G ι k i) (H ι k))) hb (Filter.Eventually.of_forall fun _ ↦ True.intro)
  refine ⟨joint,hjm,by simpa only [zero_add] using hjp,?_⟩
  intro ω hω ι
  have hh := hg ι ω (not_not.mp ((hj ω hω).2 ι))
  exact ⟨hh,(E ι).pending_policy_time (M ι) (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι) ω hh⟩

omit [Fintype I] [IsProbabilityMeasure μ] in
include hground hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside hclassify hob href in
/-- Each complete native observation has its disagreement allowance
proved from the original full-state policy event, at arbitrary family index. -/
theorem pending_family_probability :
    ∀ ι,MeasurableSet ((fun ι ↦ {ω | observe ι (fun k ↦ (E ι).supportRecord (E ι).horizon false k ω)=true}) ι) ∧ MeasurableSet ((fun ι ↦ {ω | reference ι ω=true}) ι) ∧
      μ.real (symmDiff ((fun ι ↦ {ω | observe ι (fun k ↦ (E ι).supportRecord (E ι).horizon false k ω)=true}) ι) ((fun ι ↦ {ω | reference ι ω=true}) ι)) ≤ (fun ι ↦ min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι),∑ i,conditionalRowPrice (b ι k) (G ι k i) (H ι k))) ι := by
  intro ι
  have hp := (E ι).pending_policy_probability (M ι) (stream ι) (hstream ι) (H ι) (range ι) (hH ι) (hrange ι) (R ι) (lo ι) (hi ι) (policy ι) (a ι) (K ι) (d0 ι) (b ι) (L ι) (Δ ι) (room ι) (Lg ι) (Lf ι) (hd0 ι) (hb ι) (hL ι) (hΔ ι) (hLg ι) (hLf ι) (hroom ι) (hcalendar ι) (hlo ι) (hlh ι) (hzero ι) (henter ι) (hcarry ι) (m ι) (G ι) (hm ι) (hbudget ι) (hcap ι) (hlocal ι) (hgeometry ι) (hguard ι) (hscore ι) (hbefore ι) (hready ι) (houtside ι) (observe ι) (reference ι)
    (hclassify ι) (hob ι) (href ι)
  simpa only [hground ι] using hp

omit [Fintype I] in
include hground hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside hclassify hob href in
/-- The complete native response contrast is the reference gain mass
minus loss mass, with both derived own-noise bills. This holds separately
for every declared population, validity class, frame or practice arm. -/
theorem pending_family_contrast :
    ∀ (base changed : I),
      |μ.real ((fun ι ↦ {ω | observe ι (fun k ↦ (E ι).supportRecord (E ι).horizon false k ω)=true}) changed)-μ.real ((fun ι ↦ {ω | observe ι (fun k ↦ (E ι).supportRecord (E ι).horizon false k ω)=true}) base)-
        (μ.real ((fun ι ↦ {ω | reference ι ω=true}) changed \ (fun ι ↦ {ω | reference ι ω=true}) base)-μ.real ((fun ι ↦ {ω | reference ι ω=true}) base \ (fun ι ↦ {ω | reference ι ω=true}) changed))| ≤
        (fun ι ↦ min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι),∑ i,conditionalRowPrice (b ι k) (G ι k i) (H ι k))) changed+(fun ι ↦ min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι),∑ i,conditionalRowPrice (b ι k) (G ι k i) (H ι k))) base := by
  have hf := pending_family_probability E μ hground M stream hstream H range hH hrange R lo hi policy a K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside observe reference hclassify hob href
  intro base changed
  exact (population_identity μ (hf base).1 (hf changed).1
    (hf base).2.1 (hf changed).2.1).trans
      (add_le_add (hf changed).2.2 (hf base).2.2)

include hground hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside in
/-- Every complete solution policy has its original native records
and its actual completion order when the full timing intervals separate.
All handling, correction, blocked-attempt and refractory phases are paid. -/
theorem pending_family_time :
    ∃ good : Set Ω,MeasurableSet good ∧ 1-min 1 (∑ ι,(fun ι ↦ min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι),∑ i,conditionalRowPrice (b ι k) (G ι k i) (H ι k))) ι) ≤ μ.real good ∧
      ∀ ω ∈ good,(∀ ι,∀ k < M ι,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι k ω) ∧
        ∀ (base changed : I),(fun ι ↦ ∑ k ∈ Finset.range (M ι),(hi ι k : ℝ)) changed < (fun ι ↦ ∑ k ∈ Finset.range (M ι),(lo ι k : ℝ)) base →
          (queryCutValue (E changed) (M changed) ω : ℝ) < queryCutValue (E base) (M base) ω := by
  obtain ⟨good,hgm,hgp,hg⟩ := pending_family_records E μ hground M stream hstream H range hH hrange R lo hi policy a K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside
  refine ⟨good,hgm,hgp,?_⟩
  intro ω hω
  refine ⟨fun ι ↦ (hg ω hω ι).1,?_⟩
  intro base changed hgap
  exact ((hg ω hω changed).2.2.trans_lt hgap).trans_le (hg ω hω base).2.1

include hground hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside in
/-- PI1.4's finite participant/arm log-time mean uses the joint
original-record event. Positivity and the separated endpoint means are
reference conditions; every participant and arm phase failure is paid. -/
theorem pending_family_log [DecidableEq I] (dish peg : Finset I)
    (hd : dish.Nonempty) (hp : peg.Nonempty)
    (hpos : ∀ ι ∈ dish ∪ peg,0 < (fun ι ↦ ∑ k ∈ Finset.range (M ι),(lo ι k : ℝ)) ι)
    (hgap : (∑ ι ∈ peg,Real.log ((fun ι ↦ ∑ k ∈ Finset.range (M ι),(hi ι k : ℝ)) ι))/(peg.card : ℝ) <
      (∑ ι ∈ dish,Real.log ((fun ι ↦ ∑ k ∈ Finset.range (M ι),(lo ι k : ℝ)) ι))/(dish.card : ℝ)) :
    ∃ good : Set Ω,MeasurableSet good ∧ 1-min 1 (∑ ι,(fun ι ↦ min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι),∑ i,conditionalRowPrice (b ι k) (G ι k i) (H ι k))) ι) ≤ μ.real good ∧
      ∀ ω ∈ good,(∀ ι,∀ k < M ι,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι k ω) ∧
        (∑ ι ∈ peg,Real.log (queryCutValue (E ι) (M ι) ω))/(peg.card : ℝ) <
        (∑ ι ∈ dish,Real.log (queryCutValue (E ι) (M ι) ω))/(dish.card : ℝ) := by
  obtain ⟨good,hgm,hgp,hg⟩ := pending_family_records E μ hground M stream hstream H range hH hrange R lo hi policy a K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside
  refine ⟨good,hgm,hgp,?_⟩
  intro ω hω
  refine ⟨fun ι ↦ (hg ω hω ι).1,?_⟩
  exact finite_log_times (fun ι ↦ ∑ k ∈ Finset.range (M ι),(lo ι k : ℝ)) (fun ι ↦ ∑ k ∈ Finset.range (M ι),(hi ι k : ℝ)) (fun ι ↦ (queryCutValue (E ι) (M ι) ω : ℝ))
    dish peg hd hp hpos (fun ι _ ↦ (hg ω hω ι).2) hgap

end
end MindFormal.StateExperiment
