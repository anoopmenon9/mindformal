import MindFormal.Chapters.Ch10.ReasoningPreparations.WasonStages
import MindFormal.Chapters.Ch10.ReasoningPreparations.Decoding
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set MeasureTheory ProbabilityTheory StateExperiment DescribedChoice
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The physical report names: D, 3, B, 7, done. -/
def wasonWord (branch : Bool) (cards : Fin 5 → Fin N) (k : ℕ) : Fin N :=
  cards (if k=0 then 0 else if branch && decide (k=1) then 1 else 4)

set_option maxHeartbeats 800000 in
-- Specializing the dependent phase calendar unfolds all carried-state tests.
/-- Both source branches, each with its full carried-state and
prefix-dependent input/focus certificate, end in native done before 7.
The word is instantiated here; no answer decoder or native success is supplied. -/
theorem wason_completed_branches (E : StateExperiment Ω N n T Λ J) (branch : Bool) (cards : Fin 5 → Fin N) (distinct : Function.Injective cards) (stream : Set Ω) (hstream : MeasurableSet stream)
    (H range : ℕ → ℝ≥0) (hH : ∀ k < (if branch then 3 else 2),0 < H k) (hrange : ∀ k < (if branch then 3 else 2),0 < range k)
    {dr : MindDriftData (Fin N) n T Λ} (R : ∀ k,Ω → LearningReference dr (H k))
    (lo hi : ∀ k,HorizonTime (H k : ℝ))
    (K : ℕ → Ω → Set (PhysicalState N n T Λ))
    (d0 b L Δ room Lg Lf : ℕ → ℝ)
    (hd0 : ∀ k < (if branch then 3 else 2),0 ≤ d0 k) (hb : ∀ k < (if branch then 3 else 2),0 < b k)
    (hL : ∀ k < (if branch then 3 else 2),0 ≤ L k) (hΔ : ∀ k < (if branch then 3 else 2),0 ≤ Δ k)
    (hLg : ∀ k < (if branch then 3 else 2),0 ≤ Lg k) (hLf : ∀ k < (if branch then 3 else 2),0 ≤ Lf k)
    (hroom : ∀ k < (if branch then 3 else 2),2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k) < room k)
    (hcalendar : ∀ k < (if branch then 3 else 2),(∑ j ∈ Finset.range k,H j)+H k ≤ E.horizon)
    (hlo : ∀ k < (if branch then 3 else 2),queryPause E k ≤ lo k) (hlh : ∀ k < (if branch then 3 else 2),lo k ≤ hi k)
    (hzero : ∀ ω ∈ stream,E.start.state ω ∈ K 0 ω)
    (henter : ∀ k < (if branch then 3 else 2),∀ ω ∈ stream,∀ z ∈ K k ω,‖z.val-(R k ω).start.val‖ ≤ d0 k)
    (hcarry : ∀ k,k+1 < (if branch then 3 else 2) → ∀ ω ∈ stream,∀ t : HorizonTime (H k : ℝ),
      t ∈ Icc (lo k) (hi k) → ∀ z : PhysicalState N n T Λ,
      ‖z.val-(R k ω).path t‖ ≤ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k) → z ∈ K (k+1) ω)
    (inputError focusError : ℕ → Ω → ℝ → ℝ)
    (Lu Jq Eu Eq : ℕ → ℝ)
    (hLu : ∀ k<(if branch then 3 else 2),0 ≤ Lu k) (hJq : ∀ k<(if branch then 3 else 2),0 ≤ Jq k)
    (total : ∀ k<(if branch then 3 else 2),Δ k=Lu k*Eu k+Jq k*Eq k)
    (G : ℕ → CoordinateIndex (Fin N) n T Λ → ℝ) :
    let m := fun k ω t ↦ Lu k*inputError k ω t+Jq k*focusError k ω t
    let e := fun k ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)
    let done := E.pendingPhaseRecord H R lo hi e (fun _ k _ ↦ {(wasonWord branch cards) k})
    let entered := fun k ↦ stream ∩ {ω | ∀ j < k,done j ω}
    (∀ k < (if branch then 3 else 2),∀ ω ∈ entered k,IntervalIntegrable (inputError k ω) volume 0 (H k)) →
    (∀ k < (if branch then 3 else 2),∀ ω ∈ entered k,IntervalIntegrable (focusError k ω) volume 0 (H k)) →
    (∀ k < (if branch then 3 else 2),∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
        (∫ s in (0 : ℝ)..(t : ℝ),inputError k ω s) ≤ Eu k ∧
        (∫ s in (0 : ℝ)..(t : ℝ),focusError k ω s) ≤ Eq k) →
    (∀ k < (if branch then 3 else 2),∀ ω ∈ entered k,∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
      queryCut E k ω < s → (s : WithTop ℝ≥0) ≤ queryCut E k ω+H k →
      (s : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
      ∀ x : PhysicalState N n T Λ,
      ‖x.val-((E.supportHistory ω).path (queryCutValue E k ω)).val‖ ≤ range k → ∀ i,
      ∑ j,(E.mind.amplitude
        (x.val,(E.supportHistory ω).input s,(E.supportHistory ω).pulse s) i j)^2 ≤ (G k i)^2) →
    (∀ k < (if branch then 3 else 2),∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
      ∀ z : MindState (Fin N) n T Λ,PhysicalMindState z → ‖z-(R k ω).path t‖ ≤ room k →
      ‖assembledDrift (E.supportHistory ω).data
        ((E.supportHistory ω).input ((queryCutValue E k ω : ℝ)+t))
        ((E.supportHistory ω).pulse ((queryCutValue E k ω : ℝ)+t)) z-
        learningForcing dr (H k).coe_nonneg (R k ω).input (R k ω).mode (R k ω).path t‖ ≤
        L k*‖z-(R k ω).path t‖+m k ω t) →
    (∀ k < (if branch then 3 else 2),∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
        room k+‖(R k ω).path t-(R k ω).start.val‖+d0 k < range k) →
    (∀ k < (if branch then 3 else 2),∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      ∀ z : PhysicalState N n T Λ,‖z.val-(R k ω).path t‖ ≤ room k → ∀ i,
      |(E.supportHistory ω).reads.guards false z i-
        (E.supportHistory ω).reads.guards false ((R k ω).realPath t) i| ≤
        Lg k*‖z.val-(R k ω).path t‖) →
    (∀ k < (if branch then 3 else 2),∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      ∀ z : PhysicalState N n T Λ,‖z.val-(R k ω).path t‖ ≤ room k → ∀ i,
      |(E.supportHistory ω).reads.scores false z i-
        (E.supportHistory ω).reads.scores false ((R k ω).realPath t) i| ≤
        Lf k*‖z.val-(R k ω).path t‖) →
    (∀ k < (if branch then 3 else 2),∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      queryPause E k ≤ t → t < lo k → ∀ i,
      (E.supportHistory ω).reads.guards false ((R k ω).realPath t) i < -(Lg k*e k)) →
    (∀ k < (if branch then 3 else 2),∀ ω ∈ entered k,
      Lg k*e k ≤ (E.supportHistory ω).reads.guards false ((R k ω).realPath (hi k)) ((wasonWord branch cards) k)) →
    (∀ k < (if branch then 3 else 2),∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),t ∈ Icc (lo k) (hi k) →
      ∀ i,i≠(wasonWord branch cards) k →
        (E.supportHistory ω).reads.guards false ((R k ω).realPath t) i < -(Lg k*e k)) →
    let ε := min 1 (E.ground.μ.real streamᶜ+
      ∑ k : Fin (if branch then 3 else 2),∑ i,conditionalRowPrice (b k) (G k i) (H k))
    (∃ good : Set Ω,MeasurableSet good ∧ good ⊆ stream ∧
      1-ε ≤ E.ground.μ.real good ∧ ∀ ω ∈ good,∀ k<(if branch then 3 else 2),done k ω) ∧
    1-ε ≤ E.ground.μ.real (completedOmission E E.horizon (cards 4) (cards 3)) ∧
    E.ground.μ.real (selected E E.horizon (cards 4) (cards 3)) ≤ ε ∧
    E.ground.μ.real (exactPair E E.horizon (cards 4) (cards 0) (cards 3)) ≤ ε ∧
    1-2*ε ≤ E.ground.μ.real (completedOmission E E.horizon (cards 4) (cards 3))-
      E.ground.μ.real (selected E E.horizon (cards 4) (cards 3)) ∧
    (ε<1/2 → E.ground.μ.real (exactPair E E.horizon (cards 4) (cards 0) (cards 3))<
      E.ground.μ.real (completedOmission E E.horizon (cards 4) (cards 3))) := by
  intro m e done entered hu hq budgets cap driftLocal geometry guard score before ready wrong ε
  exact wason_stages E (if branch then 3 else 2) stream hstream H range hH hrange R lo hi
    (wasonWord branch cards) K d0 b L Δ room Lg Lf hd0 hb hL hΔ hLg hLf hroom
    hcalendar hlo hlh hzero henter hcarry inputError focusError Lu Jq Eu Eq hLu hJq total
    (cards 4) (cards 0) (cards 3) (by cases branch <;> decide)
    (by cases branch <;> simp [wasonWord])
    (by
      intro k _ h
      have hh := distinct h
      change (if k=0 then (0:Fin 5) else if branch && decide (k=1) then 1 else 4)=3 at hh
      split_ifs at hh <;> norm_num at hh)
    G hu hq budgets cap driftLocal geometry guard score before ready wrong

end
end MindFormal.Logic.Reasoning
