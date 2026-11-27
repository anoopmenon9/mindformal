import MindFormal.Chapters.Ch11.PendingPolicy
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

/-- GI1.4--6 with distinct conditional budgets at every attained act.
The preceding native state enters the next phase; the whole refractory
interval is included before its true release. Input and focus budgets are
separate, and no future prefix, actual enclosure, or probability is supplied. -/
theorem wason_stages (E : StateExperiment Ω N n T Λ J) (M : ℕ) (stream : Set Ω) (hstream : MeasurableSet stream)
    (H range : ℕ → ℝ≥0) (hH : ∀ k < M,0 < H k) (hrange : ∀ k < M,0 < range k)
    {dr : MindDriftData (Fin N) n T Λ} (R : ∀ k,Ω → LearningReference dr (H k))
    (lo hi : ∀ k,HorizonTime (H k : ℝ))
    (label : ℕ → Fin N) (K : ℕ → Ω → Set (PhysicalState N n T Λ))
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
    (inputError focusError : ℕ → Ω → ℝ → ℝ)
    (Lu Jq Eu Eq : ℕ → ℝ)
    (hLu : ∀ k<M,0 ≤ Lu k) (hJq : ∀ k<M,0 ≤ Jq k)
    (total : ∀ k<M,Δ k=Lu k*Eu k+Jq k*Eq k)
    (completion d seven : Fin N) (hM : 0<M)
    (last : label (M-1)=completion) (absent : ∀ k<M,label k≠seven)
    (G : ℕ → CoordinateIndex (Fin N) n T Λ → ℝ) :
    let m := fun k ω t ↦ Lu k*inputError k ω t+Jq k*focusError k ω t
    let e := fun k ↦ 2*(d0 k+b k+Δ k)*Real.exp (2*L k*H k)
    let done := E.pendingPhaseRecord H R lo hi e (fun _ k _ ↦ {label k})
    let entered := fun k ↦ stream ∩ {ω | ∀ j < k,done j ω}
    (∀ k < M,∀ ω ∈ entered k,IntervalIntegrable (inputError k ω) volume 0 (H k)) →
    (∀ k < M,∀ ω ∈ entered k,IntervalIntegrable (focusError k ω) volume 0 (H k)) →
    (∀ k < M,∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),
      (((queryCutValue E k ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω →
        (∫ s in (0 : ℝ)..(t : ℝ),inputError k ω s) ≤ Eu k ∧
        (∫ s in (0 : ℝ)..(t : ℝ),focusError k ω s) ≤ Eq k) →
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
      Lg k*e k ≤ (E.supportHistory ω).reads.guards false ((R k ω).realPath (hi k)) (label k)) →
    (∀ k < M,∀ ω ∈ entered k,∀ t : HorizonTime (H k : ℝ),t ∈ Icc (lo k) (hi k) →
      ∀ i,i≠label k →
        (E.supportHistory ω).reads.guards false ((R k ω).realPath t) i < -(Lg k*e k)) →
    let ε := min 1 (E.ground.μ.real streamᶜ+
      ∑ k : Fin M,∑ i,conditionalRowPrice (b k) (G k i) (H k))
    (∃ good : Set Ω,MeasurableSet good ∧ good ⊆ stream ∧
      1-ε ≤ E.ground.μ.real good ∧ ∀ ω ∈ good,∀ k<M,done k ω) ∧
    1-ε ≤ E.ground.μ.real (completedOmission E E.horizon completion seven) ∧
    E.ground.μ.real (selected E E.horizon completion seven) ≤ ε ∧
    E.ground.μ.real (exactPair E E.horizon completion d seven) ≤ ε ∧
    1-2*ε ≤ E.ground.μ.real (completedOmission E E.horizon completion seven)-
      E.ground.μ.real (selected E E.horizon completion seven) ∧
    (ε<1/2 → E.ground.μ.real (exactPair E E.horizon completion d seven)<
      E.ground.μ.real (completedOmission E E.horizon completion seven)) := by
  intro m e done entered hu hq budgets cap driftLocal geometry guard score before ready wrong ε
  have hm k hk ω hω := ((hu k hk ω hω).const_mul (Lu k)).add
    ((hq k hk ω hω).const_mul (Jq k))
  have hbgt (k : ℕ) (hk : k<M) (ω : Ω) (hω : ω ∈ entered k)
      (t : HorizonTime (H k : ℝ))
      (ht : (((queryCutValue E k ω:ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ E.nativePrompt k 0 ω) :
      (∫ s in (0:ℝ)..(t:ℝ),m k ω s) ≤ Δ k := by
    have hsub : Set.uIcc (0:ℝ) t ⊆ Set.uIcc (0:ℝ) (H k) := by
      rw [uIcc_of_le t.property.1,uIcc_of_le (H k).coe_nonneg]
      exact Icc_subset_Icc le_rfl t.property.2
    dsimp [m]
    rw [intervalIntegral.integral_add ((hu k hk ω hω).mono_set hsub |>.const_mul _)
      ((hq k hk ω hω).mono_set hsub |>.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,total k hk]
    exact add_le_add (mul_le_mul_of_nonneg_left (budgets k hk ω hω t ht).1 (hLu k hk))
      (mul_le_mul_of_nonneg_left (budgets k hk ω hω t ht).2 (hJq k hk))
  obtain ⟨good,hgm,hsub,hp,hrecord⟩ := E.pending_policy M stream hstream H range hH hrange R
    lo hi (fun _ k _ ↦ {label k}) (fun k _ ↦ label k) K d0 b L Δ room Lg Lf
    hd0 hb hL hΔ hLg hLf hroom hcalendar hlo hlh hzero henter hcarry m G
    hm hbgt cap driftLocal geometry guard score before ready (by
      intro k hk ω hω t ht i hn hg
      have hi : i≠label k := by simpa using hn
      exact (not_lt_of_ge hg (wrong k hk ω hω t ht i hi)).elim)
  refine ⟨⟨good,hgm,hsub,hp,hrecord⟩,?_⟩
  apply omission_bounds E E.horizon (M-1) (fun _ ↦ 0) (fun _ ↦ E.horizon)
    label completion d seven last (fun k hk ↦ absent k (by omega)) good hgm hp
  intro ω hω k hk
  obtain ⟨hcut,t,ht,i,hi,he,_⟩ := hrecord ω hω k (by omega)
  have hil : i=label k := hi
  subst i
  refine ⟨(queryCutValue E k ω:ℝ)+t,⟨add_nonneg (queryCutValue E k ω).coe_nonneg t.property.1,?_⟩,he⟩
  have hc := hcalendar k (by omega)
  have hc' : ((∑ j ∈ Finset.range k,H j : ℝ≥0):ℝ)+(H k:ℝ) ≤ E.horizon := hc
  have ht' : (queryCutValue E k ω:ℝ) ≤ ((∑ j ∈ Finset.range k,H j : ℝ≥0):ℝ) := hcut
  linarith [t.property.2]

end
end MindFormal.Logic.Reasoning
