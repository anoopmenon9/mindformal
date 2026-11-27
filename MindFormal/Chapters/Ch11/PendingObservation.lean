import MindFormal.Chapters.Ch11.PendingPolicy
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory DescribedChoice
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

variable (M : ℕ) (stream : Set Ω) (hstream : MeasurableSet stream)
    (H range : ℕ → ℝ≥0) (hH : ∀ k < M,0 < H k) (hrange : ∀ k < M,0 < range k)
    {dr : MindDriftData (Fin N) n T Λ} (R : ∀ k,Ω → LearningReference dr (H k))
    (lo hi : ∀ k,HorizonTime (H k : ℝ))
    (policy : Ω → (k : ℕ) → (Fin k → ActionSlot (Fin N)) → Set (Fin N))
    (a : ℕ → Ω → Fin N) (K : ℕ → Ω → Set (PhysicalState N n T Λ))
    (d0 b L Δ room Lg Lf : ℕ → ℝ)
    (hd0 : ∀ k < M,0 ≤ d0 k) (hb : ∀ k < M,0 < b k)
    (hL : ∀ k < M,0 ≤ L k) (hΔ : ∀ k < M,0 ≤ Δ k)
    (hLg : ∀ k < M,0 ≤ Lg k) (hLf : ∀ k < M,0 ≤ Lf k)
    (hroom : ∀ k < M,2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k) < room k)
    (hcalendar : ∀ k < M,(∑ j ∈ Finset.range k,H j)+H k ≤ E.horizon)
    (hlo : ∀ k < M,queryPause E k ≤ lo k) (hlh : ∀ k < M,lo k ≤ hi k)
    (hzero : ∀ ω ∈ stream,E.start.state ω ∈ K 0 ω)
    (henter : ∀ k < M,∀ ω ∈ stream,∀ z ∈ K k ω,‖z.val-(R k ω).start.val‖ ≤ d0 k)
    (hcarry : ∀ k,k+1 < M → ∀ ω ∈ stream,∀ t : HorizonTime (H k : ℝ),
      t ∈ Icc (lo k) (hi k) → ∀ z : PhysicalState N n T Λ,
      ‖z.val-(R k ω).path t‖ ≤ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k) → z ∈ K (k+1) ω)
    (m : ℕ → Ω → ℝ → ℝ) (G : ℕ → CoordinateIndex (Fin N) n T Λ → ℝ)


variable (hm : ∀ k < M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,IntervalIntegrable (m k ω) volume 0 (H k))
variable (hbudget : ∀ k < M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
        (∫ s in (0 : ℝ)..(t : ℝ),m k ω s) ≤ Δ k)
variable (hcap : ∀ k < M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
      queryCut E k ω < s → (s : WithTop ℝ≥0) ≤ queryCut E k ω+H k →
      (s : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
      ∀ x : PhysicalState N n T Λ,
      ‖x.val-((E.supportHistory ω).path (queryCutValue E k ω)).val‖ ≤ range k → ∀ i,
      ∑ j,(E.mind.amplitude
        (x.val,(E.supportHistory ω).input s,(E.supportHistory ω).pulse s) i j)^2 ≤ (G k i)^2)
variable (hlocal : ∀ k < M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
      ∀ z : MindState (Fin N) n T Λ,PhysicalMindState z → ‖z-(R k ω).path t‖ ≤ room k →
      ‖assembledDrift (E.supportHistory ω).data
        ((E.supportHistory ω).input ((queryCutValue E k ω : ℝ)+t))
        ((E.supportHistory ω).pulse ((queryCutValue E k ω : ℝ)+t)) z-
        learningForcing dr (H k).coe_nonneg (R k ω).input (R k ω).mode (R k ω).path t‖ ≤
        L k*‖z-(R k ω).path t‖+m k ω t)
variable (hgeometry : ∀ k < M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
        room k+‖(R k ω).path t-(R k ω).start.val‖+d0 k < range k)
variable (hguard : ∀ k < M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ t : HorizonTime (H k : ℝ),
      ∀ z : PhysicalState N n T Λ,‖z.val-(R k ω).path t‖ ≤ room k → ∀ i,
      |(E.supportHistory ω).reads.guards false z i-
        (E.supportHistory ω).reads.guards false ((R k ω).realPath t) i| ≤
        Lg k*‖z.val-(R k ω).path t‖)
variable (hscore : ∀ k < M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ t : HorizonTime (H k : ℝ),
      ∀ z : PhysicalState N n T Λ,‖z.val-(R k ω).path t‖ ≤ room k → ∀ i,
      |(E.supportHistory ω).reads.scores false z i-
        (E.supportHistory ω).reads.scores false ((R k ω).realPath t) i| ≤
        Lf k*‖z.val-(R k ω).path t‖)
variable (hbefore : ∀ k < M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ t : HorizonTime (H k : ℝ),
      queryPause E k ≤ t → t < lo k → ∀ i,
      (E.supportHistory ω).reads.guards false ((R k ω).realPath t) i < -(Lg k*(fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) k))
variable (hready : ∀ k < M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,
      Lg k*(fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) k ≤ (E.supportHistory ω).reads.guards false ((R k ω).realPath (hi k)) (a k ω))
variable (houtside : ∀ k < M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ t : HorizonTime (H k : ℝ),t ∈ Icc (lo k) (hi k) →
      ∀ i,i ∉ policy ω k (fun j ↦ E.supportRecord E.horizon false j ω) →
      -(Lg k*(fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) k) ≤ (E.supportHistory ω).reads.guards false ((R k ω).realPath t) i →
      ∃ w,Lg k*(fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) k ≤ (E.supportHistory ω).reads.guards false ((R k ω).realPath t) w ∧
        (E.supportHistory ω).reads.scores false ((R k ω).realPath t) i+2*(Lf k*(fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) k) <
          (E.supportHistory ω).reads.scores false ((R k ω).realPath t) w)

include hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside in
/-- The external complete-response scoring is applied to every attained
native slot. Its compatibility premise is about arbitrary finite words of the
specified policy, not about native correctness or its chance. -/
theorem pending_policy_observation (observe : (Fin M → ActionSlot (Fin N)) → Bool) (reference : Ω → Bool)
    (hclassify : ∀ ω ∈ stream,∀ word : Fin M → ActionSlot (Fin N),
      (∀ k : Fin M,∃ i ∈ policy ω k
        (fun j ↦ word ⟨j,(j.isLt.trans k.isLt)⟩),(word k).2=Sum.inl i) →
      observe word=reference ω) :
    ∃ good : Set Ω,MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (E.ground.μ.real streamᶜ+∑ k : Fin M,∑ i,conditionalRowPrice (b k) (G k i) (H k)) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,(∀ k < M,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) k ω) ∧
        observe (fun k ↦ E.supportRecord E.horizon false k ω)=reference ω := by
  obtain ⟨good,hgm,hgs,hgp,hg⟩ := E.pending_policy M stream hstream H range hH hrange R lo hi policy a K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside
  refine ⟨good,hgm,hgs,hgp,fun ω hω ↦ ⟨hg ω hω,?_⟩⟩
  apply hclassify ω (hgs hω) _
  intro k
  obtain ⟨_,t,_,i,hi,he,_⟩ := hg ω hω k k.isLt
  exact ⟨i,hi,congrArg Prod.snd he⟩

include hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside in
/-- The native disagreement bill is derived from the common phase event.
The only probability in the assumptions is the primitive preparation/stream
mass; no native certificate chance is an input. -/
theorem pending_policy_probability (observe : (Fin M → ActionSlot (Fin N)) → Bool) (reference : Ω → Bool)
    (hclassify : ∀ ω ∈ stream,∀ word : Fin M → ActionSlot (Fin N),
      (∀ k : Fin M,∃ i ∈ policy ω k
        (fun j ↦ word ⟨j,(j.isLt.trans k.isLt)⟩),(word k).2=Sum.inl i) →
      observe word=reference ω)
    (hob : Measurable observe) (href : Measurable reference) :
    MeasurableSet {ω | observe (fun k ↦ E.supportRecord E.horizon false k ω)=true} ∧
    MeasurableSet {ω | reference ω=true} ∧
    E.ground.μ.real (symmDiff
      {ω | observe (fun k ↦ E.supportRecord E.horizon false k ω)=true}
      {ω | reference ω=true}) ≤ min 1 (E.ground.μ.real streamᶜ+∑ k : Fin M,∑ i,conditionalRowPrice (b k) (G k i) (H k)) := by
  have := E.ground.probability
  have hnat : Measurable (fun ω ↦ observe (fun k ↦ E.supportRecord E.horizon false k ω)) :=
    hob.comp (Measurable.of_eval (fun k : Fin M ↦ E.support_record_measurable E.horizon false k))
  refine ⟨hnat (measurableSet_singleton true),href (measurableSet_singleton true),?_⟩
  obtain ⟨good,hgm,_,hgp,hg⟩ := E.pending_policy_observation M stream hstream H range hH hrange R lo hi policy a K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside observe reference hclassify
  have hbad : E.ground.μ.real goodᶜ ≤ min 1 (E.ground.μ.real streamᶜ+∑ k : Fin M,∑ i,conditionalRowPrice (b k) (G k i) (H k)) := by
    have hh := probReal_add_probReal_compl (μ := E.ground.μ) hgm
    linarith
  apply (measureReal_mono (μ := E.ground.μ) (s₂ := goodᶜ) ?_).trans hbad
  intro ω hω hgood
  have he := (hg ω hgood).2
  simp only [mem_symmDiff,mem_ofPred_eq,he,and_not_self,or_self] at hω

end
end MindFormal.StateExperiment
