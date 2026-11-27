import MindFormal.Chapters.Ch11.PendingWord
import MindFormal.Run.ReferenceConvolution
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

variable (houtside : ∀ ι : I,∀ k < (M ι),∀ ω ∈ ((fun ι k ↦ stream ι ∩ {ω | ∀ j < k,(fun ι ↦ (E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) ((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) (policy ι)) ι j ω}) ι) k,∀ t : HorizonTime ((H ι) k : ℝ),t ∈ Icc ((lo ι) k) ((hi ι) k) →
      ∀ i,i ∉ (policy ι) ω k (fun j ↦ (E ι).supportRecord (E ι).horizon false j ω) →
      -((Lg ι) k*((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) k) ≤ ((E ι).supportHistory ω).reads.guards false (((R ι) k ω).realPath t) i →
      ∃ w,(Lg ι) k*((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) k ≤ ((E ι).supportHistory ω).reads.guards false (((R ι) k ω).realPath t) w ∧
        ((E ι).supportHistory ω).reads.scores false (((R ι) k ω).realPath t) i+2*((Lf ι) k*((fun ι k ↦ 2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ι) k) <
          ((E ι).supportHistory ω).reads.scores false (((R ι) k ω).realPath t) w)

variable (targetFloor : I → ℕ → ℝ)
  (htarget : ∀ ι k,k < M ι → ∀ ω ∈ {ω | ω ∈ stream ι ∧ ∀ j < k,(E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) (fun j ↦ 2*(d0 ι j+b ι j+Δ ι j)*Real.exp (2*L ι j*H ι j)) (policy ι) j ω},
    ∀ t ∈ Ioc (0 : ℝ) (hi ι k : ℝ),targetFloor ι k ≤ (R ι k ω).target (a ι k ω) t)
  (hcalibration : ∀ ι k,k < M ι → ∀ ω ∈ {ω | ω ∈ stream ι ∧ ∀ j < k,(E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι) (fun j ↦ 2*(d0 ι j+b ι j+Δ ι j)*Real.exp (2*L ι j*H ι j)) (policy ι) j ω},
    ∀ z : PhysicalState N n T Λ,
    referenceActivity (dr ι).activity.ν (targetFloor ι k)
      (mindActivity (R ι k ω).start.val (a ι k ω)) (hi ι k) ≤ mindActivity z.val (a ι k ω) →
      Lg ι k*(2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ≤ ((E ι).supportHistory ω).reads.guards false z (a ι k ω))

include hground hstream hH hrange hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry hm hbudget hcap hlocal hgeometry hguard hscore hbefore houtside htarget hcalibration in
/-- The worst-content full target bound is integrated before the native
read is tested. Applying the complete finite word theorem then gives every
item's answer and later justification, with its retained state and returns.
All declared items, familiar or unfamiliar and including opposition, enter
the same finite union; the item labels never enter the mind's equations. -/
theorem pending_uniform_word
    (word : ∀ ι,Ω → Fin (M ι) → Fin N)
    (hword : ∀ ι ω (k : Fin (M ι)) past i,
      i ∈ policy ι ω k past → i=word ι ω k) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (∑ ι,min 1 (μ.real (stream ι)ᶜ+
        ∑ k : Fin (M ι),∑ i,conditionalRowPrice (b ι k) (G ι k i) (H ι k))) ≤ μ.real good ∧
      ∀ ω ∈ good,∀ ι,∀ k : Fin (M ι),
        ∃ t : HorizonTime (H ι k : ℝ),t ∈ Icc (lo ι k) (hi ι k) ∧
          (E ι).supportRecord (E ι).horizon false k ω=
            ((queryCutValue (E ι) k ω : ℝ)+t,Sum.inl (word ι ω k)) := by
  have hready ι k (hk : k < M ι) ω
      (hω : ω ∈ stream ι ∧ ∀ j < k,(E ι).pendingPhaseRecord (H ι) (R ι) (lo ι) (hi ι)
        (fun j ↦ 2*(d0 ι j+b ι j+Δ ι j)*Real.exp (2*L ι j*H ι j)) (policy ι) j ω) :
      Lg ι k*(2*(d0 ι k+b ι k+Δ ι k)*Real.exp (2*L ι k*H ι k)) ≤
        ((E ι).supportHistory ω).reads.guards false ((R ι k ω).realPath (hi ι k)) (a ι k ω) := by
    apply hcalibration ι k hk ω hω
    have ht := (learningReference_activity_bounds (R ι k ω) (a ι k ω)
      (c := targetFloor ι k) (t0 := 0) le_rfl (hi ι k).property.1 (hi ι k).property.2).1
        (htarget ι k hk ω hω)
    rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ (show (0 : ℝ) ∈ Icc 0 (H ι k : ℝ) from ⟨le_rfl,(H ι k).coe_nonneg⟩),
      learningReference_initial] at ht
    simpa only [sub_zero,mindActivity,LearningReference.realPath,ContinuousMap.coe_IccExtend] using ht
  exact pending_family_word E μ hground M stream hstream H range hH hrange R lo hi policy a K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G hm hbudget hcap hlocal hgeometry hguard hscore hbefore hready houtside word hword

end
end MindFormal.StateExperiment
