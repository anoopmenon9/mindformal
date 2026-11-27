import MindFormal.Chapters.Ch11.PendingPolicy
import MindFormal.Run.PendingDeferral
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
    (H range : ℕ → ℝ≥0) (hH : ∀ k ≤ M,0 < H k) (hrange : ∀ k ≤ M,0 < range k)
    {dr : MindDriftData (Fin N) n T Λ} (R : ∀ k,Ω → LearningReference dr (H k))
    (lo hi : ∀ k,HorizonTime (H k : ℝ))
    (policy : Ω → (k : ℕ) → (Fin k → ActionSlot (Fin N)) → Set (Fin N))
    (a : ℕ → Ω → Fin N) (K : ℕ → Ω → Set (PhysicalState N n T Λ))
    (d0 b L Δ room Lg Lf : ℕ → ℝ)
    (hd0 : ∀ k ≤ M,0 ≤ d0 k) (hb : ∀ k ≤ M,0 < b k)
    (hL : ∀ k ≤ M,0 ≤ L k) (hΔ : ∀ k ≤ M,0 ≤ Δ k)
    (hLg : ∀ k ≤ M,0 ≤ Lg k) (hLf : ∀ k ≤ M,0 ≤ Lf k)
    (hroom : ∀ k ≤ M,2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k) < room k)
    (hcalendar : ∀ k ≤ M,(∑ j ∈ Finset.range k,H j)+H k ≤ E.horizon)
    (hlo : ∀ k ≤ M,queryPause E k ≤ lo k) (hlh : ∀ k ≤ M,lo k ≤ hi k)
    (hzero : ∀ ω ∈ stream,E.start.state ω ∈ K 0 ω)
    (henter : ∀ k ≤ M,∀ ω ∈ stream,∀ z ∈ K k ω,‖z.val-(R k ω).start.val‖ ≤ d0 k)
    (hcarry : ∀ k,k+1 ≤ M → ∀ ω ∈ stream,∀ t : HorizonTime (H k : ℝ),
      t ∈ Icc (lo k) (hi k) → ∀ z : PhysicalState N n T Λ,
      ‖z.val-(R k ω).path t‖ ≤ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k) → z ∈ K (k+1) ω)
    (m : ℕ → Ω → ℝ → ℝ) (G : ℕ → CoordinateIndex (Fin N) n T Λ → ℝ)


variable (hm : ∀ k ≤ M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,IntervalIntegrable (m k ω) volume 0 (H k))
variable (hbudget : ∀ k ≤ M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
        (∫ s in (0 : ℝ)..(t : ℝ),m k ω s) ≤ Δ k)
variable (hcap : ∀ k ≤ M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
      queryCut E k ω < s → (s : WithTop ℝ≥0) ≤ queryCut E k ω+H k →
      (s : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
      ∀ x : PhysicalState N n T Λ,
      ‖x.val-((E.supportHistory ω).path (queryCutValue E k ω)).val‖ ≤ range k → ∀ i,
      ∑ j,(E.mind.amplitude
        (x.val,(E.supportHistory ω).input s,(E.supportHistory ω).pulse s) i j)^2 ≤ (G k i)^2)
variable (hlocal : ∀ k ≤ M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
      ∀ z : MindState (Fin N) n T Λ,PhysicalMindState z → ‖z-(R k ω).path t‖ ≤ room k →
      ‖assembledDrift (E.supportHistory ω).data
        ((E.supportHistory ω).input ((queryCutValue E k ω : ℝ)+t))
        ((E.supportHistory ω).pulse ((queryCutValue E k ω : ℝ)+t)) z-
        learningForcing dr (H k).coe_nonneg (R k ω).input (R k ω).mode (R k ω).path t‖ ≤
        L k*‖z-(R k ω).path t‖+m k ω t)
variable (hgeometry : ∀ k ≤ M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
        room k+‖(R k ω).path t-(R k ω).start.val‖+d0 k < range k)
variable (hguard : ∀ k ≤ M,∀ ω ∈ (fun k : ℕ ↦ stream ∩ {ω : Ω | ∀ j < k,(E.pendingPhaseRecord H R lo hi (fun k : ℕ ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy) j ω}) k,∀ t : HorizonTime (H k : ℝ),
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

variable (endorse : Fin N)
  (hprefix : ∀ ω (k : ℕ),k < M → ∀ past i,i ∈ policy ω k past → i ≠ endorse)
  (hnegative : ∀ ω ∈ stream ∩ {ω | ∀ j < M,E.pendingPhaseRecord H R lo hi
      (fun k ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)) policy j ω},
    ∀ t : HorizonTime (H M : ℝ),queryPause E M ≤ t →
      ∀ i,(E.supportHistory ω).reads.guards false ((R M ω).realPath t) i <
        -(Lg M*(2*(d0 M+b M+Δ M)*Real.exp (2*L M*H M))))

include hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside hnegative hprefix in
/-- The complete address/return prior and the actual timeout share one
measurable own-noise event. Every earlier slot is nonendorsing, and every
later native slot is excluded through the attained-cut-relative deadline.
No endpoint absence, assumed native chance, or post-act envelope is used. -/
theorem pending_timeout :
    let e := fun k ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)
    let price := min 1 (E.ground.μ.real streamᶜ+
      ∑ k : Fin M,∑ i,conditionalRowPrice (b k) (G k i) (H k))
    let tailPrice := ∑ i,conditionalRowPrice (b M) (G M i) (H M)
    ∃ good : Set Ω,MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (price+tailPrice) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,(∀ k < M,E.pendingPhaseRecord H R lo hi e policy k ω) ∧
        ∀ j t i,E.supportRecord E.horizon false j ω=(t,Sum.inl i) →
          t ≤ (queryCutValue E M ω : ℝ)+H M → i ≠ endorse := by
  intro e price tailPrice
  have := E.ground.probability
  obtain ⟨prior,hpm,hps,hpp,hp⟩ := E.pending_policy M stream hstream H range (fun k hk ↦ hH k hk.le) (fun k hk ↦ hrange k hk.le) R lo hi policy a K d0 b L Δ room Lg Lf (fun k hk ↦ hd0 k hk.le) (fun k hk ↦ hb k hk.le) (fun k hk ↦ hL k hk.le) (fun k hk ↦ hΔ k hk.le) (fun k hk ↦ hLg k hk.le) (fun k hk ↦ hLf k hk.le) (fun k hk ↦ hroom k hk.le) (fun k hk ↦ hcalendar k hk.le) (fun k hk ↦ hlo k hk.le) (fun k hk ↦ hlh k hk.le) hzero (fun k hk ↦ henter k hk.le) (fun k hk ↦ hcarry k hk.le) m G (fun k hk ↦ hm k hk.le) (fun k hk ↦ hbudget k hk.le) (fun k hk ↦ hcap k hk.le) (fun k hk ↦ hlocal k hk.le) (fun k hk ↦ hgeometry k hk.le) (fun k hk ↦ hguard k hk.le) hscore hbefore hready houtside
  let B := stream ∩ {ω | ∀ j < M,E.pendingPhaseRecord H R lo hi e policy j ω}
  have entry := E.pending_record_entry (M+1) stream H R lo hi e policy K hzero
    (fun k hk ↦ hcarry k (by omega)) M (by omega)
  obtain ⟨tail,htm,htp,ht⟩ := E.pendingPhase_event
    (queryCut_stopping E M) (E.isStoppingTime_nativePrompt M 0) (queryCutValue E M)
    (H M) (range M) (hH M le_rfl) (hrange M le_rfl) B
    (fun ω hω ↦ (entry ω hω).1) (R M)
    (hd0 M le_rfl) (hb M le_rfl) (hL M le_rfl) (hΔ M le_rfl)
    (fun ω hω ↦ henter M le_rfl ω hω.1 _ (entry ω hω).2.1)
    (m M) (hm M le_rfl) (hbudget M le_rfl) (G M) (hcap M le_rfl)
    (hlocal M le_rfl) (hgeometry M le_rfl) (hroom M le_rfl)
  have htc : E.ground.μ.real tailᶜ ≤ tailPrice := by
    have hh := probReal_add_probReal_compl (μ := E.ground.μ) htm
    linarith
  obtain ⟨good,hgm,hgs,hg,hgp⟩ := finite_certificate_event E.ground.μ prior hpm
    (ε := price) hpp (fun _ : Unit ↦ tailᶜ) (fun _ ↦ tailPrice) (fun _ ↦ htc)
    (Filter.Eventually.of_forall fun _ ↦ True.intro)
  refine ⟨good,hgm,(fun _ hω ↦ hps (hgs hω)),by simpa using hgp,?_⟩
  intro ω hω
  have hrec := hp ω (hgs hω)
  have hB : ω ∈ B := ⟨hps (hgs hω),hrec⟩
  have ent := entry ω hB
  have hend : queryCutValue E M ω+H M ≤ E.horizon := by
    calc
      _ ≤ (∑ j ∈ Finset.range M,H j)+H M := add_le_add ent.2.2.1 le_rfl
      _ ≤ _ := hcalendar M le_rfl
  have htω : ω ∈ tail := not_not.mp ((hg ω hω).2 ())
  have hafter := (E.supportHistory ω).pending_after E.horizon (queryCutValue E M ω)
    (H M) M (R M ω) (hLg M le_rfl)
    (by
      rw [ent.2.2.2]
      have hpa : 0 ≤ queryPause E M := by
        unfold queryPause
        split_ifs
        · rfl
        · exact E.own.data.toPhysicalNoiseData.pause_pos false |>.le
      linarith)
    (by
      intro t hκ
      exact (ht ω htω).2 hB hend t (by
        simpa only [nativePrompt,WithTop.coe_zero,add_zero] using hκ))
    (hguard M le_rfl ω hB)
    (by
      intro t hrel
      rw [ent.2.2.2] at hrel
      exact hnegative ω hB t (by linarith))
  have hn := ((E.supportHistory ω).native E.horizon false).prefix_timeout M
    ((queryCutValue E M ω : ℝ)+H M) {endorse}
    (by
      intro j hj t i he
      obtain ⟨_,v,_,w,hw,hr,_⟩ := hrec j hj
      have hr' := (E.support_record_event_iff E.horizon false j ω _ w).mp hr
      have hi : i=w := (congrArg Prod.snd (Option.some.inj (he.symm.trans hr')))
      subst i
      exact hprefix ω j hj _ w hw)
    hafter
  refine ⟨hrec,?_⟩
  intro j t i he htD
  exact hn j t i ((E.support_record_event_iff E.horizon false j ω t i).mp he) htD

/-- A finite-prefix deadline read on the existing record type. -/
def responseCut (M : ℕ) (word : ℕ → ActionSlot (Fin N)) : ℝ :=
  if M=0 then 0 else (word (M-1)).1

include hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside hnegative hprefix in
/-- A timeout is transferred to the declared response interpretation.
Compatibility is a primitive rule on arbitrary record words, including all
slots before the deadline; it supplies no native event or probability. -/
theorem pending_timeout_probability
    (observe : (ℕ → ActionSlot (Fin N)) → Bool) (reference : Ω → Bool)
    (hclassify : ∀ ω ∈ stream,∀ word : ℕ → ActionSlot (Fin N),
      (∀ k < M,∃ i ∈ policy ω k (fun j ↦ word j),(word k).2=Sum.inl i) →
      (∀ j t i,word j=(t,Sum.inl i) → t ≤ responseCut M word+H M → i≠endorse) →
      observe word=reference ω)
    (hob : Measurable observe) (href : Measurable reference) :
    MeasurableSet {ω | observe (fun k ↦ E.supportRecord E.horizon false k ω)=true} ∧
    MeasurableSet {ω | reference ω=true} ∧
    E.ground.μ.real (symmDiff
      {ω | observe (fun k ↦ E.supportRecord E.horizon false k ω)=true}
      {ω | reference ω=true}) ≤ min 1 (min 1 (E.ground.μ.real streamᶜ+∑ k : Fin M,∑ i,conditionalRowPrice (b k) (G k i) (H k))+∑ i,conditionalRowPrice (b M) (G M i) (H M)) := by
  have := E.ground.probability
  have hnat : Measurable (fun ω ↦ observe (fun k ↦ E.supportRecord E.horizon false k ω)) :=
    hob.comp (Measurable.of_eval (fun k : ℕ ↦ E.support_record_measurable E.horizon false k))
  refine ⟨hnat (measurableSet_singleton true),href (measurableSet_singleton true),?_⟩
  obtain ⟨good,hgm,hgs,hgp,hg⟩ := E.pending_timeout M stream hstream H range hH hrange R lo hi policy a K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside endorse hprefix hnegative
  have hbad : E.ground.μ.real goodᶜ ≤ min 1 (min 1 (E.ground.μ.real streamᶜ+∑ k : Fin M,∑ i,conditionalRowPrice (b k) (G k i) (H k))+∑ i,conditionalRowPrice (b M) (G M i) (H M)) := by
    have hh := probReal_add_probReal_compl (μ := E.ground.μ) hgm
    linarith
  apply (measureReal_mono (μ := E.ground.μ) (s₂ := goodᶜ) ?_).trans hbad
  intro ω hω hgood
  have hr := (hg ω hgood).1
  have hcut : responseCut M (fun k ↦ E.supportRecord E.horizon false k ω)=
      (queryCutValue E M ω : ℝ) := by
    cases M with
    | zero => simp [responseCut,queryCutValue]
    | succ j =>
      obtain ⟨_,t,_,i,_,he,_⟩ := hr j (by omega)
      have hq := queryCut_next E E.horizon j he
      simp only [responseCut,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,he]
      rw [hq.2.1,Real.coe_toNNReal _ hq.1]
  have he : observe (fun k ↦ E.supportRecord E.horizon false k ω)=reference ω := by
    apply hclassify ω (hgs hgood) _
    · intro k hk
      obtain ⟨_,t,_,i,hi,he,_⟩ := hr k hk
      exact ⟨i,hi,congrArg Prod.snd he⟩
    · intro j t i hrec ht
      rw [hcut] at ht
      exact (hg ω hgood).2 j t i hrec ht
  simp only [mem_symmDiff,mem_ofPred_eq,he,and_not_self,or_self] at hω

end
end MindFormal.StateExperiment
