import MindFormal.Chapters.Ch11.PendingPopulation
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

variable {Ω I : Type*} [MeasurableSpace Ω]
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

include hground hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside hclassify hob href in
/-- Complete native records accompany the arbitrary preparation-mixture
comparison. The supplied decoder is a rule on finite words of the declared
language repertoire; it does not assert an actual act or its probability. -/
theorem pending_response_population :
    (∀ ι,∃ good : Set Ω,MeasurableSet good ∧ good ⊆ stream ι ∧
      1-min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι),∑ i,
        conditionalRowPrice (b ι k) (G ι k i) (H ι k)) ≤ μ.real good ∧
      ∀ ω ∈ good,∀ k < M ι,(E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι)
        (fun k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) (policy ι) k ω) ∧
    (type_of% (pending_population E μ hground M stream hstream H range hH hrange R lo hi policy a K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside observe reference hclassify hob href)) := by
  constructor
  · intro ι
    have hp := (E ι).pending_policy (M ι) (stream ι) (hstream ι) (H ι) (range ι) (hH ι) (hrange ι) (R ι) (lo ι) (hi ι) (policy ι) (a ι) (K ι) (d0 ι) (b ι) (L ι) (Δ ι) (room ι) (Lg ι) (Lf ι) (hd0 ι) (hb ι) (hL ι) (hΔ ι) (hLg ι) (hLf ι) (hroom ι) (hcalendar ι) (hlo ι) (hlh ι) (hzero ι) (henter ι) (hcarry ι) (m ι) (G ι) (hm ι) (hbudget ι) (hcap ι) (hlocal ι) (hgeometry ι) (hguard ι) (hscore ι) (hbefore ι) (hready ι) (houtside ι)
    simpa only [hground ι] using hp
  · exact pending_population E μ hground M stream hstream H range hH hrange R lo hi policy a K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside observe reference hclassify hob href

include hground hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside hclassify hob href in
/-- A certified separated pair has a native contrast at least one minus
both complete bills; neither silence nor noncompletion is scored as refusal. -/
theorem pending_separated_responses (base changed : I)
    (hbase : ∀ ω,reference base ω=false) (hchanged : ∀ ω,reference changed ω=true) :
    let p := fun ι ↦ μ.real {ω | observe ι (fun k ↦ (E ι).supportRecord (E ι).horizon false k ω)=true}
    let price := fun ι ↦ min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι),∑ i,
      conditionalRowPrice (b ι k) (G ι k i) (H ι k))
    1-price changed-price base ≤ p changed-p base ∧
      (price changed+price base < 1 → p base < p changed) := by
  intro p price
  have hh := pending_family_contrast E μ hground M stream hstream H range hH hrange R lo hi policy a K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside observe reference hclassify hob href base changed
  have hbe : {ω | reference base ω=true}=(∅ : Set Ω) := by simp [hbase]
  have hce : {ω | reference changed ω=true}=(univ : Set Ω) := by simp [hchanged]
  dsimp only at hh
  rw [hbe,hce] at hh
  simp only [sdiff_empty,empty_sdiff,probReal_univ,measureReal_empty,sub_zero] at hh
  have hl := (abs_le.mp hh).1
  change -(price changed+price base) ≤ p changed-p base-1 at hl
  constructor
  · linarith
  · intro hgap
    linarith

end
end MindFormal.StateExperiment
