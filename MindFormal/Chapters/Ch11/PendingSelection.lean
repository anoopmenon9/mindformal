import MindFormal.Chapters.Ch11.PendingPolicy
import MindFormal.Run.NativePrefixExclusion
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
/-- Both required cards and an attained finish, in either allowed order.
The original race still contains every irrelevant card, repetition and done.
Every act before the attained finish is one of the two required selections. -/
theorem pending_permission (hM : M=3) (action missing finish : Fin N)
    (hne : action ≠ missing ∧ action ≠ finish ∧ missing ≠ finish)
    (hselect : ∀ ω ∈ stream,∀ past i,i ∈ policy ω 0 past → i=action ∨ i=missing)
    (hsecond : ∀ ω ∈ stream,∀ past i,i ∈ policy ω 1 past →
      ((past 0).2=Sum.inl action → i=missing) ∧ ((past 0).2=Sum.inl missing → i=action))
    (hfinish : ∀ ω ∈ stream,∀ past i,i ∈ policy ω 2 past → i=finish) :
    ∃ good : Set Ω,MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (E.ground.μ.real streamᶜ+∑ k : Fin M,∑ i,
        conditionalRowPrice (b k) (G k i) (H k)) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,∃ t0 t1 td i j,
        ((i=action ∧ j=missing) ∨ (i=missing ∧ j=action)) ∧ i ≠ j ∧
        t0 < t1 ∧ t1 < td ∧
        E.supportRecord E.horizon false 0 ω=(t0,Sum.inl i) ∧
        E.supportRecord E.horizon false 1 ω=(t1,Sum.inl j) ∧
        E.supportRecord E.horizon false 2 ω=(td,Sum.inl finish) ∧
        ∀ k t z,E.supportRecord E.horizon false k ω=(t,Sum.inl z) → t < td →
          z=action ∨ z=missing := by
  obtain ⟨good,hgm,hgs,hgp,hg⟩ := E.pending_policy M stream hstream H range hH hrange R lo hi policy a K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside
  refine ⟨good,hgm,hgs,hgp,?_⟩
  intro ω hω
  obtain ⟨_,v0,_,i,hi,hr0,_⟩ := hg ω hω 0 (by omega)
  obtain ⟨_,v1,_,j,hj,hr1,_⟩ := hg ω hω 1 (by omega)
  obtain ⟨_,vd,_,d,hd,hrd,_⟩ := hg ω hω 2 (by omega)
  have hid := hfinish ω (hgs hω) _ d hd
  subst d
  have hs0 := hselect ω (hgs hω) _ i hi
  have hs1 := hsecond ω (hgs hω) _ j hj
  have hpair : (i=action ∧ j=missing) ∨ (i=missing ∧ j=action) := by
    rcases hs0 with hia | him
    · exact Or.inl ⟨hia,hs1.1 (by
        change (E.supportRecord E.horizon false 0 ω).2=Sum.inl action
        simpa only [hia] using congrArg Prod.snd hr0)⟩
    · exact Or.inr ⟨him,hs1.2 (by
        change (E.supportRecord E.horizon false 0 ω).2=Sum.inl missing
        simpa only [him] using congrArg Prod.snd hr0)⟩
  have hn0 := (E.support_record_event_iff E.horizon false 0 ω _ i).mp hr0
  have hn1 := (E.support_record_event_iff E.horizon false 1 ω _ j).mp hr1
  have hnd := (E.support_record_event_iff E.horizon false 2 ω _ finish).mp hrd
  have h01 := native_event_separated ((E.supportHistory ω).native E.horizon false)
    (by omega : 0 < 1) hn0 hn1
  have h1d := native_event_separated ((E.supportHistory ω).native E.horizon false)
    (by omega : 1 < 2) hn1 hnd
  have hpos := ((E.supportHistory ω).native E.horizon false).positive_pause
  refine ⟨_,_,_,i,j,hpair,?_,by linarith,by linarith,hr0,hr1,hrd,?_⟩
  · rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hne.1
    · exact hne.1.symm
  · intro k t z hr ht
    have hk := ((E.supportHistory ω).native E.horizon false).before_index hnd
      ((E.support_record_event_iff E.horizon false k ω t z).mp hr) ht
    have hh : k=0 ∨ k=1 := by omega
    rcases hh with rfl | rfl
    · have hz := congrArg Prod.snd (hr.symm.trans hr0)
      have hi' : z=i := Sum.inl.inj hz
      rcases hpair with h | h
      · exact Or.inl (hi'.trans h.1)
      · exact Or.inr (hi'.trans h.1)
    · have hz := congrArg Prod.snd (hr.symm.trans hr1)
      have hi' : z=j := Sum.inl.inj hz
      rcases hpair with h | h
      · exact Or.inr (hi'.trans h.2)
      · exact Or.inl (hi'.trans h.2)

include hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside in
/-- The implicit branch attains done after the action-taken card, and
strictly before every negative-card selection in the complete native history.
This derives an incomplete response, rather than denying a sufficient bound. -/
theorem pending_early_finish (hM : M=2) (action missing finish : Fin N)
    (hne : action ≠ missing ∧ finish ≠ missing)
    (hfirst : ∀ ω ∈ stream,∀ past i,i ∈ policy ω 0 past → i=action)
    (hfinish : ∀ ω ∈ stream,∀ past i,i ∈ policy ω 1 past → i=finish) :
    ∃ good : Set Ω,MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (E.ground.μ.real streamᶜ+∑ k : Fin M,∑ i,
        conditionalRowPrice (b k) (G k i) (H k)) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,∃ ta td,ta < td ∧
        E.supportRecord E.horizon false 0 ω=(ta,Sum.inl action) ∧
        E.supportRecord E.horizon false 1 ω=(td,Sum.inl finish) ∧
        ∀ k t,E.supportRecord E.horizon false k ω=(t,Sum.inl missing) → td < t := by
  obtain ⟨good,hgm,hgs,hgp,hg⟩ := E.pending_policy M stream hstream H range hH hrange R lo hi policy a K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside
  refine ⟨good,hgm,hgs,hgp,?_⟩
  intro ω hω
  obtain ⟨_,va,_,a',ha,hra,_⟩ := hg ω hω 0 (by omega)
  obtain ⟨_,vd,_,d,hd,hrd,_⟩ := hg ω hω 1 (by omega)
  have hia := hfirst ω (hgs hω) _ a' ha
  have hid := hfinish ω (hgs hω) _ d hd
  subst a'; subst d
  have hna := (E.support_record_event_iff E.horizon false 0 ω _ action).mp hra
  have hnd := (E.support_record_event_iff E.horizon false 1 ω _ finish).mp hrd
  have hsep := native_event_separated ((E.supportHistory ω).native E.horizon false)
    (by omega : 0 < 1) hna hnd
  refine ⟨_,_,by linarith [((E.supportHistory ω).native E.horizon false).positive_pause],hra,hrd,?_⟩
  intro k t he
  apply ((E.supportHistory ω).native E.horizon false).finish_before_missing 1 _ finish missing hnd hne.2 ?_
    k t ((E.support_record_event_iff E.horizon false k ω t missing).mp he)
  intro j hj s i hi
  have hj0 : j=0 := by omega
  subst j
  have hh := congrArg Prod.snd (Option.some.inj (hi.symm.trans hna))
  have hiA : i=action := hh
  simpa only [hiA] using hne.1

end
end MindFormal.StateExperiment
