import MindFormal.Run.PendingPhase
import MindFormal.Run.PendingRead
import MindFormal.Chapters.Ch13.DescribedClock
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

/-- A predicate of the existing native record and full state, not another
record or a supplied certificate. The policy can inspect only earlier slots. -/
def pendingPhaseRecord (H : ℕ → ℝ≥0)
    {dr : MindDriftData (Fin N) n T Λ} (R : ∀ k, Ω → LearningReference dr (H k))
    (lo hi : ∀ k, HorizonTime (H k : ℝ)) (e : ℕ → ℝ)
    (policy : Ω → (k : ℕ) → (Fin k → ActionSlot (Fin N)) → Set (Fin N))
    (k : ℕ) (ω : Ω) : Prop :=
  queryCutValue E k ω ≤ ∑ j ∈ Finset.range k,H j ∧
  ∃ t : HorizonTime (H k : ℝ),t ∈ Icc (lo k) (hi k) ∧
    ∃ i ∈ policy ω k (fun j ↦ E.supportRecord E.horizon false j ω),
      E.supportRecord E.horizon false k ω =
        ((queryCutValue E k ω : ℝ)+t,Sum.inl i) ∧
      ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ ≤ e k

/-- The entering enclosure and release follow from the immediately
preceding attained record, with the complete physical state retained. -/
theorem pending_record_entry (M : ℕ) (stream : Set Ω) (H : ℕ → ℝ≥0)
    {dr : MindDriftData (Fin N) n T Λ} (R : ∀ k,Ω → LearningReference dr (H k))
    (lo hi : ∀ k,HorizonTime (H k : ℝ)) (e : ℕ → ℝ)
    (policy : Ω → (k : ℕ) → (Fin k → ActionSlot (Fin N)) → Set (Fin N))
    (K : ℕ → Ω → Set (PhysicalState N n T Λ))
    (hzero : ∀ ω ∈ stream,E.start.state ω ∈ K 0 ω)
    (hcarry : ∀ k,k+1 < M → ∀ ω ∈ stream,∀ t : HorizonTime (H k : ℝ),
      t ∈ Icc (lo k) (hi k) → ∀ z : PhysicalState N n T Λ,
      ‖z.val-(R k ω).path t‖ ≤ e k → z ∈ K (k+1) ω)
    (k : ℕ) (hk : k < M) (ω : Ω)
    (hω : ω ∈ stream ∧ ∀ j < k,E.pendingPhaseRecord H R lo hi e policy j ω) :
      queryCut E k ω=queryCutValue E k ω ∧
      (E.supportHistory ω).realPath (queryCutValue E k ω) ∈ K k ω ∧
      queryCutValue E k ω ≤ ∑ j ∈ Finset.range k,H j ∧
      ((E.supportHistory ω).native E.horizon false).release k=
        (queryCutValue E k ω : ℝ)+queryPause E k := by
  cases k with
  | zero =>
    simp only [queryCut,queryCutValue,queryPause,ite_true,Finset.range_zero,Finset.sum_empty,
      NNReal.coe_zero,WithTop.coe_zero,add_zero,le_refl,true_and]
    refine ⟨?_,((E.supportHistory ω).native E.horizon false).initial_release⟩
    have hz := physicalGlobal_state_zero (E.supportHistory ω)
    have hz' : (E.supportHistory ω).realPath 0=E.start.state ω := Subtype.ext hz
    rw [hz']
    exact hzero ω hω.1
  | succ k =>
    obtain ⟨hp,t,ht,i,hiC,he,herr⟩ := hω.2 k (Nat.lt_succ_self k)
    have hn := queryCut_next E E.horizon k he
    have hpval : (queryCutValue E (k+1) ω : ℝ)=(queryCutValue E k ω : ℝ)+t := by
      rw [hn.2.1,Real.coe_toNNReal _ hn.1]
    refine ⟨hn.2.2.1.trans (congrArg (fun r : ℝ≥0 ↦ (r : WithTop ℝ≥0)) hn.2.1.symm),?_,?_,?_⟩
    · rw [hpval]
      exact hcarry k hk ω hω.1 t ht ((E.supportHistory ω).realPath _) herr
    · rw [Finset.sum_range_succ]
      apply NNReal.coe_le_coe.mp
      rw [hpval,NNReal.coe_add]
      have hp' : (queryCutValue E k ω : ℝ) ≤ (∑ j ∈ Finset.range k,H j : ℝ≥0) := hp
      linarith [t.property.2]
    · rw [hn.2.2.2,hpval]

/-- A finite generated native policy on one original own-noise experiment.
Every phase starts at the preceding attained act, includes its refractory
interval, and stops at its own next act. Arbitrary physical-state enclosure
transport derives the entering error; no phase success, native interval or
failure chance is supplied. All scalar prices are summed on one event. -/
theorem pending_policy (M : ℕ) (stream : Set Ω) (hstream : MeasurableSet stream)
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
    (m : ℕ → Ω → ℝ → ℝ) (G : ℕ → CoordinateIndex (Fin N) n T Λ → ℝ) :
    let e := fun k ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)
    let done := E.pendingPhaseRecord H R lo hi e policy
    let entered := fun k ↦ stream ∩ {ω | ∀ j < k,done j ω}
    (∀ k < M,∀ ω ∈ entered k,IntervalIntegrable (m k ω) volume 0 (H k)) →
    (∀ k < M,∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
        (∫ s in (0 : ℝ)..(t : ℝ),m k ω s) ≤ Δ k) →
    (∀ k < M,∀ ω ∈ entered k,∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
      queryCut E k ω < s → (s : WithTop ℝ≥0) ≤ queryCut E k ω+H k →
      (s : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
      ∀ x : PhysicalState N n T Λ,
      ‖x.val-((E.supportHistory ω).path (queryCutValue E k ω)).val‖ ≤ range k → ∀ i,
      ∑ j,(E.mind.amplitude
        (x.val,(E.supportHistory ω).input s,(E.supportHistory ω).pulse s) i j)^2 ≤ (G k i)^2) →
    (∀ k < M,∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
      ∀ z : MindState (Fin N) n T Λ,PhysicalMindState z → ‖z-(R k ω).path t‖ ≤ room k →
      ‖assembledDrift (E.supportHistory ω).data
        ((E.supportHistory ω).input ((queryCutValue E k ω : ℝ)+t))
        ((E.supportHistory ω).pulse ((queryCutValue E k ω : ℝ)+t)) z-
        learningForcing dr (H k).coe_nonneg (R k ω).input (R k ω).mode (R k ω).path t‖ ≤
        L k*‖z-(R k ω).path t‖+m k ω t) →
    (∀ k < M,∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
        room k+‖(R k ω).path t-(R k ω).start.val‖+d0 k < range k) →
    (∀ k < M,∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      ∀ z : PhysicalState N n T Λ,‖z.val-(R k ω).path t‖ ≤ room k → ∀ i,
      |(E.supportHistory ω).reads.guards false z i-
        (E.supportHistory ω).reads.guards false ((R k ω).realPath t) i| ≤
        Lg k*‖z.val-(R k ω).path t‖) →
    (∀ k < M,∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      ∀ z : PhysicalState N n T Λ,‖z.val-(R k ω).path t‖ ≤ room k → ∀ i,
      |(E.supportHistory ω).reads.scores false z i-
        (E.supportHistory ω).reads.scores false ((R k ω).realPath t) i| ≤
        Lf k*‖z.val-(R k ω).path t‖) →
    (∀ k < M,∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      queryPause E k ≤ t → t < lo k → ∀ i,
      (E.supportHistory ω).reads.guards false ((R k ω).realPath t) i < -(Lg k*e k)) →
    (∀ k < M,∀ ω ∈ entered k,
      Lg k*e k ≤ (E.supportHistory ω).reads.guards false ((R k ω).realPath (hi k)) (a k ω)) →
    (∀ k < M,∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),t ∈ Icc (lo k) (hi k) →
      ∀ i,i ∉ policy ω k (fun j ↦ E.supportRecord E.horizon false j ω) →
      -(Lg k*e k) ≤ (E.supportHistory ω).reads.guards false ((R k ω).realPath t) i →
      ∃ w,Lg k*e k ≤ (E.supportHistory ω).reads.guards false ((R k ω).realPath t) w ∧
        (E.supportHistory ω).reads.scores false ((R k ω).realPath t) i+2*(Lf k*e k) <
          (E.supportHistory ω).reads.scores false ((R k ω).realPath t) w) →
    ∃ good : Set Ω,MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (E.ground.μ.real streamᶜ+
        ∑ k : Fin M,∑ i,conditionalRowPrice (b k) (G k i) (H k)) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,∀ k < M,done k ω := by
  intro e done entered hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside
  have := E.ground.probability
  have entry := E.pending_record_entry M stream H R lo hi e policy K hzero hcarry
  have phases (k : Fin M) : ∃ good : Set Ω,MeasurableSet good ∧
      1-(∑ i,conditionalRowPrice (b k) (G k i) (H k)) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,ω ∈ entered k → done k ω := by
    obtain ⟨good,hgm,hgp,hg⟩ := E.pendingPhase_event
      (queryCut_stopping E k) (E.isStoppingTime_nativePrompt k 0) (queryCutValue E k)
      (H k) (range k) (hH k k.isLt) (hrange k k.isLt) (entered k)
      (fun ω hω ↦ (entry k k.isLt ω hω).1) (R k)
      (hd0 k k.isLt) (hb k k.isLt) (hL k k.isLt) (hΔ k k.isLt)
      (fun ω hω ↦ henter k k.isLt ω hω.1 _ (entry k k.isLt ω hω).2.1)
      (m k) (hm k k.isLt) (hbudget k k.isLt) (G k) (hcap k k.isLt)
      (hlocal k k.isLt) (hgeometry k k.isLt) (hroom k k.isLt)
    refine ⟨good,hgm,hgp,?_⟩
    intro ω hω hB
    have ent := entry k k.isLt ω hB
    have hend : queryCutValue E k ω+H k ≤ E.horizon := by
      apply NNReal.coe_le_coe.mp
      have hp' : (queryCutValue E k ω : ℝ) ≤ (∑ j ∈ Finset.range k,H j : ℝ≥0) := ent.2.2.1
      have hh : ((∑ j ∈ Finset.range k,H j : ℝ≥0)+H k : ℝ≥0) ≤ E.horizon := hcalendar k k.isLt
      have hh' : (((∑ j ∈ Finset.range k,H j : ℝ≥0)+H k : ℝ≥0) : ℝ) ≤ E.horizon := hh
      simp only [NNReal.coe_add] at hh' ⊢
      linarith
    have hpause : 0 ≤ queryPause E k := by
      unfold queryPause
      split_ifs
      · rfl
      · exact E.own.data.toPhysicalNoiseData.pause_pos false |>.le
    obtain ⟨t,ht,i,hiC,he,herr⟩ := (E.supportHistory ω).pending_read E.horizon
      (queryCutValue E k ω) (H k) k (R k ω) (lo k) (hi k)
      (policy ω k (fun j ↦ E.supportRecord E.horizon false j ω)) (a k ω)
      (hLg k k.isLt) (hLf k k.isLt)
      ⟨by rw [ent.2.2.2]; linarith,by rw [ent.2.2.2]; linarith [hlo k k.isLt]⟩
      (hlh k k.isLt) (by
        have hh : ((queryCutValue E k ω+H k : ℝ≥0) : ℝ) ≤ E.horizon := hend
        simp only [NNReal.coe_add] at hh
        linarith [(hi k).property.2])
      (by
        intro t hκ
        exact (hg ω hω).2 hB hend t (by simpa only [nativePrompt,WithTop.coe_zero,add_zero] using hκ))
      (hguard k k.isLt ω hB) (hscore k k.isLt ω hB)
      (by intro t ht htl; rw [ent.2.2.2] at ht
          exact hbefore k k.isLt ω hB t (by linarith) htl)
      (hready k k.isLt ω hB) (houtside k k.isLt ω hB)
    exact ⟨ent.2.2.1,t,ht,i,hiC,(E.support_record_event_iff E.horizon false k ω _ i).mpr he,herr⟩
  choose phase hmphase hmassphase hphase using phases
  obtain ⟨good,hgm,hgs,hg,hgp⟩ := finite_certificate_event E.ground.μ stream hstream
    (ε := E.ground.μ.real streamᶜ) (by
      have hh := probReal_add_probReal_compl (μ := E.ground.μ) hstream
      linarith)
    (fun k ↦ (phase k)ᶜ) (fun k ↦ ∑ i,conditionalRowPrice (b k) (G k i) (H k))
    (fun k ↦ by
      have hh := probReal_add_probReal_compl (μ := E.ground.μ) (hmphase k)
      linarith [hmassphase k]) (ae_of_all _ fun _ ↦ True.intro)
  refine ⟨good,hgm,hgs,hgp,?_⟩
  intro ω hω k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hn : ω ∈ phase ⟨k,hk⟩ := not_not.mp ((hg ω hω).2 ⟨k,hk⟩)
    exact hphase ⟨k,hk⟩ ω hn ⟨hgs hω,fun j hj ↦ ih j hj (hj.trans hk)⟩

end
end MindFormal.StateExperiment
