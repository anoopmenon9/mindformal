import MindFormal.Chapters.Ch11.PendingTimeout
import MindFormal.Chapters.Ch11.PendingObservation
import MindFormal.Tools.AverageContrasts
import MindFormal.Chapters.Ch08.MediumRace
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory DescribedChoice
open scoped NNReal BigOperators

variable {Ω I : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  (E : I → StateExperiment Ω N n T Λ J)
  (μ : Measure Ω) [IsProbabilityMeasure μ] (hground : ∀ ι,(E ι).ground.μ=μ)
  (timesOut : I → Bool)

variable (M : I → ℕ)
    (stream : I → Set Ω)
    (hstream : ∀ ι : I,MeasurableSet (stream ι))
    (H range : I → ℕ → ℝ≥0)
    (hH : ∀ ι : I,∀ k ≤ (M ι),0 < (H ι) k)
    (hrange : ∀ ι : I,∀ k ≤ (M ι),0 < (range ι) k)
    {dr : I → MindDriftData (Fin N) n T Λ}
    (R : ∀ ι : I,∀ k,Ω → LearningReference (dr ι) ((H ι) k))
    (lo hi : ∀ ι : I,∀ k,HorizonTime ((H ι) k : ℝ))
    (policy : I → Ω → (k : ℕ) → (Fin k → ActionSlot (Fin N)) → Set (Fin N))
    (a : I → ℕ → Ω → Fin N)
    (K : I → ℕ → Ω → Set (PhysicalState N n T Λ))
    (d0 b L Δ room Lg Lf : I → ℕ → ℝ)
    (hd0 : ∀ ι : I,∀ k ≤ (M ι),0 ≤ (d0 ι) k)
    (hb : ∀ ι : I,∀ k ≤ (M ι),0 < (b ι) k)
    (hL : ∀ ι : I,∀ k ≤ (M ι),0 ≤ (L ι) k)
    (hΔ : ∀ ι : I,∀ k ≤ (M ι),0 ≤ (Δ ι) k)
    (hLg : ∀ ι : I,∀ k ≤ (M ι),0 ≤ (Lg ι) k)
    (hLf : ∀ ι : I,∀ k ≤ (M ι),0 ≤ (Lf ι) k)
    (hroom : ∀ ι : I,∀ k ≤ (M ι),2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k) < (room ι) k)
    (hcalendar : ∀ ι : I,∀ k ≤ (M ι),(∑ j ∈ Finset.range k,(H ι) j)+(H ι) k ≤ (E ι).horizon)
    (hlo : ∀ ι : I,∀ k ≤ (M ι),queryPause (E ι) k ≤ (lo ι) k)
    (hlh : ∀ ι : I,∀ k ≤ (M ι),(lo ι) k ≤ (hi ι) k)
    (hzero : ∀ ι : I,∀ ω ∈ (stream ι),(E ι).start.state ω ∈ (K ι) 0 ω)
    (henter : ∀ ι : I,∀ k ≤ (M ι),∀ ω ∈ (stream ι),∀ z ∈ (K ι) k ω,‖z.val-((R ι) k ω).start.val‖ ≤ (d0 ι) k)
    (hcarry : ∀ ι : I,∀ k,k+1 ≤ (M ι) → ∀ ω ∈ (stream ι),∀ t : HorizonTime ((H ι) k : ℝ),
      t ∈ Icc ((lo ι) k) ((hi ι) k) → ∀ z : PhysicalState N n T Λ,
      ‖z.val-((R ι) k ω).path t‖ ≤ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k) → z ∈ (K ι) (k+1) ω)
    (m : I → ℕ → Ω → ℝ → ℝ)
    (G : I → ℕ → CoordinateIndex (Fin N) n T Λ → ℝ)
    (hm : ∀ ι : I,∀ k ≤ (M ι),∀ ω ∈ (fun k : ℕ ↦ (stream ι) ∩ {ω : Ω | ∀ j < k,((E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) (fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) (policy ι)) j ω}) k,IntervalIntegrable ((m ι) k ω) volume 0 ((H ι) k))
    (hbudget : ∀ ι : I,∀ k ≤ (M ι),∀ ω ∈ (fun k : ℕ ↦ (stream ι) ∩ {ω : Ω | ∀ j < k,((E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) (fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) (policy ι)) j ω}) k,∀ t : HorizonTime ((H ι) k : ℝ),
      (((queryCutValue (E ι) k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ (E ι).nativePrompt k 0 ω →
        (∫ s in (0 : ℝ)..(t : ℝ),(m ι) k ω s) ≤ (Δ ι) k)
    (hcap : ∀ ι : I,∀ k ≤ (M ι),∀ ω ∈ (fun k : ℕ ↦ (stream ι) ∩ {ω : Ω | ∀ j < k,((E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) (fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) (policy ι)) j ω}) k,∀ s ∈ Ioc (0 : ℝ≥0) (E ι).horizon,
      queryCut (E ι) k ω < s → (s : WithTop ℝ≥0) ≤ queryCut (E ι) k ω+(H ι) k →
      (s : WithTop ℝ≥0) ≤ (E ι).nativePrompt k 0 ω →
      ∀ x : PhysicalState N n T Λ,
      ‖x.val-(((E ι).supportHistory ω).path (queryCutValue (E ι) k ω)).val‖ ≤ (range ι) k → ∀ i,
      ∑ j,((E ι).mind.amplitude
        (x.val,((E ι).supportHistory ω).input s,((E ι).supportHistory ω).pulse s) i j)^2 ≤ ((G ι) k i)^2)
    (hlocal : ∀ ι : I,∀ k ≤ (M ι),∀ ω ∈ (fun k : ℕ ↦ (stream ι) ∩ {ω : Ω | ∀ j < k,((E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) (fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) (policy ι)) j ω}) k,∀ t : HorizonTime ((H ι) k : ℝ),
      (((queryCutValue (E ι) k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ (E ι).nativePrompt k 0 ω →
      ∀ z : MindState (Fin N) n T Λ,PhysicalMindState z → ‖z-((R ι) k ω).path t‖ ≤ (room ι) k →
      ‖assembledDrift ((E ι).supportHistory ω).data
        (((E ι).supportHistory ω).input ((queryCutValue (E ι) k ω : ℝ)+t))
        (((E ι).supportHistory ω).pulse ((queryCutValue (E ι) k ω : ℝ)+t)) z-
        learningForcing (dr ι) ((H ι) k).coe_nonneg ((R ι) k ω).input ((R ι) k ω).mode ((R ι) k ω).path t‖ ≤
        (L ι) k*‖z-((R ι) k ω).path t‖+(m ι) k ω t)
    (hgeometry : ∀ ι : I,∀ k ≤ (M ι),∀ ω ∈ (fun k : ℕ ↦ (stream ι) ∩ {ω : Ω | ∀ j < k,((E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) (fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) (policy ι)) j ω}) k,∀ t : HorizonTime ((H ι) k : ℝ),
      (((queryCutValue (E ι) k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ (E ι).nativePrompt k 0 ω →
        (room ι) k+‖((R ι) k ω).path t-((R ι) k ω).start.val‖+(d0 ι) k < (range ι) k)
    (hguard : ∀ ι : I,∀ k ≤ (M ι),∀ ω ∈ (fun k : ℕ ↦ (stream ι) ∩ {ω : Ω | ∀ j < k,((E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) (fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) (policy ι)) j ω}) k,∀ t : HorizonTime ((H ι) k : ℝ),
      ∀ z : PhysicalState N n T Λ,‖z.val-((R ι) k ω).path t‖ ≤ (room ι) k → ∀ i,
      |((E ι).supportHistory ω).reads.guards false z i-
        ((E ι).supportHistory ω).reads.guards false (((R ι) k ω).realPath t) i| ≤
        (Lg ι) k*‖z.val-((R ι) k ω).path t‖)
    (hscore : ∀ ι : I,∀ k ≤ (M ι),(k < (M ι) ∨ timesOut ι=false) →∀ ω ∈ (fun k : ℕ ↦ (stream ι) ∩ {ω : Ω | ∀ j < k,((E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) (fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) (policy ι)) j ω}) k,∀ t : HorizonTime ((H ι) k : ℝ),
      ∀ z : PhysicalState N n T Λ,‖z.val-((R ι) k ω).path t‖ ≤ (room ι) k → ∀ i,
      |((E ι).supportHistory ω).reads.scores false z i-
        ((E ι).supportHistory ω).reads.scores false (((R ι) k ω).realPath t) i| ≤
        (Lf ι) k*‖z.val-((R ι) k ω).path t‖)
    (hbefore : ∀ ι : I,∀ k ≤ (M ι),(k < (M ι) ∨ timesOut ι=false) →∀ ω ∈ (fun k : ℕ ↦ (stream ι) ∩ {ω : Ω | ∀ j < k,((E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) (fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) (policy ι)) j ω}) k,∀ t : HorizonTime ((H ι) k : ℝ),
      queryPause (E ι) k ≤ t → t < (lo ι) k → ∀ i,
      ((E ι).supportHistory ω).reads.guards false (((R ι) k ω).realPath t) i < -((Lg ι) k*(fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) k))
    (hready : ∀ ι : I,∀ k ≤ (M ι),(k < (M ι) ∨ timesOut ι=false) →∀ ω ∈ (fun k : ℕ ↦ (stream ι) ∩ {ω : Ω | ∀ j < k,((E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) (fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) (policy ι)) j ω}) k,
      (Lg ι) k*(fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) k ≤ ((E ι).supportHistory ω).reads.guards false (((R ι) k ω).realPath ((hi ι) k)) ((a ι) k ω))
    (houtside : ∀ ι : I,∀ k ≤ (M ι),(k < (M ι) ∨ timesOut ι=false) →∀ ω ∈ (fun k : ℕ ↦ (stream ι) ∩ {ω : Ω | ∀ j < k,((E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) (fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) (policy ι)) j ω}) k,∀ t : HorizonTime ((H ι) k : ℝ),t ∈ Icc ((lo ι) k) ((hi ι) k) →
      ∀ i,i ∉ (policy ι) ω k (fun j ↦ (E ι).supportRecord (E ι).horizon false j ω) →
      -((Lg ι) k*(fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) k) ≤ ((E ι).supportHistory ω).reads.guards false (((R ι) k ω).realPath t) i →
      ∃ w,(Lg ι) k*(fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) k ≤ ((E ι).supportHistory ω).reads.guards false (((R ι) k ω).realPath t) w ∧
        ((E ι).supportHistory ω).reads.scores false (((R ι) k ω).realPath t) i+2*((Lf ι) k*(fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) k) <
          ((E ι).supportHistory ω).reads.scores false (((R ι) k ω).realPath t) w)

variable (endorse : I → Fin N)
  (hprefix : ∀ ι ω (k : ℕ),k < M ι → ∀ past i,i ∈ policy ι ω k past → i≠endorse ι)
variable (hnegative : ∀ ι,timesOut ι=true → ∀ ω ∈ stream ι ∩
    {ω | ∀ j < M ι,(E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι)
      (fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) (policy ι) j ω},
    ∀ t : HorizonTime (H ι (M ι) : ℝ),queryPause (E ι) (M ι) ≤ t →
      ∀ i,((E ι).supportHistory ω).reads.guards false ((R ι (M ι) ω).realPath t) i <
        -(Lg ι (M ι)*((fun k : ℕ ↦ 2*((d0 ι) k+(b ι) k+(Δ ι) k)*Real.exp (2*(L ι) k*(H ι) k)) (M ι))))

variable (observe : ∀ ι,(Fin (M ι+1) → ActionSlot (Fin N)) → Bool)
  (reference : I → Ω → Bool)
  (hcomplete : ∀ ι,timesOut ι=false → ∀ ω ∈ stream ι,
    ∀ word : Fin (M ι+1) → ActionSlot (Fin N),
      (∀ k : Fin (M ι+1),∃ i ∈ policy ι ω k
        (fun j ↦ word ⟨j,(j.isLt.trans k.isLt)⟩),(word k).2=Sum.inl i) →
      observe ι word=reference ι ω)
  (htimeout : ∀ ι,timesOut ι=true → ∀ ω ∈ stream ι,
    ∀ word : ℕ → ActionSlot (Fin N),
      (∀ k < M ι,∃ i ∈ policy ι ω k (fun j ↦ word j),(word k).2=Sum.inl i) →
      (∀ j t i,word j=(t,Sum.inl i) →
        t ≤ responseCut (M ι) word+H ι (M ι) → i≠endorse ι) →
      observe ι (fun k ↦ word k)=reference ι ω)
  (hob : ∀ ι,Measurable (observe ι)) (href : ∀ ι,Measurable (reference ι))

include hground hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside hprefix hnegative hcomplete htimeout hob href in
/-- Complete answering and actual timeout branches have one preparation
comparison. Both are derived from the original full-state own-noise process;
the timeout branch excludes all earlier as well as terminal endorsements.
Arbitrary preparation integration therefore pays both full branch bills. -/
theorem pending_branch_population :
    let p := (fun ι ↦ μ.real {ω | observe ι (fun k ↦ (E ι).supportRecord (E ι).horizon false k ω)=true})
    let refEvent := (fun ι ↦ {ω | reference ι ω=true})
    let price := fun ι ↦ (if timesOut ι then min 1 (min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι),∑ i,conditionalRowPrice (b ι k) (G ι k i) (H ι k))+(∑ i,conditionalRowPrice (b ι (M ι)) (G ι (M ι) i) (H ι (M ι)))) else min 1 (μ.real (stream ι)ᶜ+∑ k : Fin (M ι+1),∑ i,conditionalRowPrice (b ι k) (G ι k i) (H ι k)))
    (∀ base changed,
      |p changed-p base-(μ.real (refEvent changed \ refEvent base)-
        μ.real (refEvent base \ refEvent changed))| ≤ price changed+price base ∧
      (price changed+price base < μ.real (refEvent changed \ refEvent base)-
        μ.real (refEvent base \ refEvent changed) → p base < p changed)) ∧
    (∀ {P : Type*} [MeasurableSpace P] (ν : Measure P) (base changed : P → I),
      let gain := fun s ↦ μ.real (refEvent (changed s) \ refEvent (base s))-
        μ.real (refEvent (base s) \ refEvent (changed s))
      let cost := fun s ↦ price (changed s)+price (base s)
      Integrable (fun s ↦ p (base s)) ν → Integrable (fun s ↦ p (changed s)) ν →
      Integrable gain ν → Integrable cost ν →
      |((∫ s,p (changed s) ∂ν)-(∫ s,p (base s) ∂ν))-(∫ s,gain s ∂ν)| ≤ ∫ s,cost s ∂ν ∧
      ((∫ s,cost s ∂ν) < (∫ s,gain s ∂ν) → (∫ s,p (base s) ∂ν) < (∫ s,p (changed s) ∂ν))) := by
  intro p refEvent price
  have hf : ∀ ι,MeasurableSet {ω | observe ι (fun k ↦
      (E ι).supportRecord (E ι).horizon false k ω)=true} ∧
      MeasurableSet (refEvent ι) ∧ μ.real (symmDiff
        {ω | observe ι (fun k ↦ (E ι).supportRecord (E ι).horizon false k ω)=true}
        (refEvent ι)) ≤ price ι := by
    intro ι
    cases hcase : timesOut ι with
    | false =>
      have hh := (E ι).pending_policy_probability (M ι+1) (stream ι) (hstream ι) (H ι) (range ι) (fun k hk ↦ hH ι k (by omega)) (fun k hk ↦ hrange ι k (by omega)) (R ι) (lo ι) (hi ι) (policy ι) (a ι) (K ι) (d0 ι) (b ι) (L ι) (Δ ι) (room ι) (Lg ι) (Lf ι) (fun k hk ↦ hd0 ι k (by omega)) (fun k hk ↦ hb ι k (by omega)) (fun k hk ↦ hL ι k (by omega)) (fun k hk ↦ hΔ ι k (by omega)) (fun k hk ↦ hLg ι k (by omega)) (fun k hk ↦ hLf ι k (by omega)) (fun k hk ↦ hroom ι k (by omega)) (fun k hk ↦ hcalendar ι k (by omega)) (fun k hk ↦ hlo ι k (by omega)) (fun k hk ↦ hlh ι k (by omega)) (hzero ι) (fun k hk ↦ henter ι k (by omega)) (fun k hk ↦ hcarry ι k (by omega)) (m ι) (G ι) (fun k hk ↦ hm ι k (by omega)) (fun k hk ↦ hbudget ι k (by omega)) (fun k hk ↦ hcap ι k (by omega)) (fun k hk ↦ hlocal ι k (by omega)) (fun k hk ↦ hgeometry ι k (by omega)) (fun k hk ↦ hguard ι k (by omega)) (fun k hk ↦ hscore ι k (by omega) (Or.inr hcase)) (fun k hk ↦ hbefore ι k (by omega) (Or.inr hcase)) (fun k hk ↦ hready ι k (by omega) (Or.inr hcase)) (fun k hk ↦ houtside ι k (by omega) (Or.inr hcase))
        (observe ι) (reference ι) (hcomplete ι hcase) (hob ι) (href ι)
      simpa only [price,refEvent,hground ι,hcase,Bool.false_eq_true,ite_false] using hh
    | true =>
      have hh := (E ι).pending_timeout_probability (M ι) (stream ι) (hstream ι) (H ι) (range ι) (fun k hk ↦ hH ι k hk) (fun k hk ↦ hrange ι k hk) (R ι) (lo ι) (hi ι) (policy ι) (a ι) (K ι) (d0 ι) (b ι) (L ι) (Δ ι) (room ι) (Lg ι) (Lf ι) (fun k hk ↦ hd0 ι k hk) (fun k hk ↦ hb ι k hk) (fun k hk ↦ hL ι k hk) (fun k hk ↦ hΔ ι k hk) (fun k hk ↦ hLg ι k hk) (fun k hk ↦ hLf ι k hk) (fun k hk ↦ hroom ι k hk) (fun k hk ↦ hcalendar ι k hk) (fun k hk ↦ hlo ι k hk) (fun k hk ↦ hlh ι k hk) (hzero ι) (fun k hk ↦ henter ι k hk) (fun k hk ↦ hcarry ι k hk) (m ι) (G ι) (fun k hk ↦ hm ι k hk) (fun k hk ↦ hbudget ι k hk) (fun k hk ↦ hcap ι k hk) (fun k hk ↦ hlocal ι k hk) (fun k hk ↦ hgeometry ι k hk) (fun k hk ↦ hguard ι k hk) (fun k hk ↦ hscore ι k hk.le (Or.inl hk)) (fun k hk ↦ hbefore ι k hk.le (Or.inl hk)) (fun k hk ↦ hready ι k hk.le (Or.inl hk)) (fun k hk ↦ houtside ι k hk.le (Or.inl hk))
        (endorse ι) (hprefix ι) (hnegative ι hcase)
        (fun word ↦ observe ι (fun k ↦ word k)) (reference ι)
        (htimeout ι hcase)
        ((hob ι).comp (Measurable.of_eval (fun k : Fin (M ι+1) ↦ measurable_pi_apply (k : ℕ))))
        (href ι)
      simpa only [price,refEvent,hground ι,hcase,ite_true] using hh
  have hc : ∀ base changed,|p changed-p base-
      (μ.real (refEvent changed \ refEvent base)-μ.real (refEvent base \ refEvent changed))| ≤
        price changed+price base := by
    intro base changed
    exact (population_identity μ (hf base).1 (hf changed).1
      (hf base).2.1 (hf changed).2.1).trans
        (add_le_add (hf changed).2.2 (hf base).2.2)
  exact average_contrasts p
    (fun base changed ↦ μ.real (refEvent changed \ refEvent base)-μ.real (refEvent base \ refEvent changed))
    (fun base changed ↦ price changed+price base) hc

end
end MindFormal.StateExperiment
