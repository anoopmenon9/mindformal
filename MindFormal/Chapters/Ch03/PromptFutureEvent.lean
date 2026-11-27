import MindFormal.Chapters.Ch03.PreparationBudget
import MindFormal.Run.PromptRangeClosure
import MindFormal.Run.NativePrompt
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- FR8 on a complete prompt family: price the original future rows,
normalize by the observed group, and remove the first state-range exit.
Only primitive range and loading bounds enter. -/
theorem prompt_future_event {Ht : ℝ≥0} (B : OwnBox E Ht)
    {K : Type*} [Fintype K] {Φ : MindState (Fin N) n T Λ → K → ℝ}
    (hΦ : Continuous Φ) (R : ℝ≥0) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration τ)
    (p : Ω → ℝ≥0) (h : ℝ≥0) (hh : 0 < h)
    (group P : Set Ω) (hg : MeasurableSet group) (hP : MeasurableSet P)
    (hknown : MeasurableSet[hτ.measurableSpace] (group ∩ P))
    (hpos : 0 < E.ground.μ.real group) {ε : ℝ} (hε : 0 ≤ ε)
    (hpre : E.ground.μ.real Pᶜ ≤ ε) (hHt : Ht ≤ E.horizon)
    (past d G : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hd : ∀ c, 0 < d c)
    (hprep : ∀ ω ∈ group ∩ P,
      E.own.data.toPhysicalNoiseData.Good ω ∧ ω ∈ B.stream ∧
      p ω+h ≤ Ht ∧ τ ω=p ω ∧
      ∀ s ≤ p ω, ∀ c, |(E.supportHistory ω).driver s c| ≤ past c)
    (hallow : ∀ c, past c+d c < B.allowance c)
    (hinside : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ‖Φ s‖ < R)
    (hcap : ∀ ω ∈ group ∩ P, ∀ hist, ChronologicalHistory hist →
      ∀ s ∈ Ioc (0 : ℝ≥0) E.horizon, τ ω < s → (s : WithTop ℝ≥0) ≤ τ ω+h →
      ∀ x : PhysicalState N n T Λ, ‖Φ x.val‖ ≤ R → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude
        (x.val,strictPastInput E.world.world s hist ω,q) c j)^2 ≤ (G c)^2) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ group ∩ P ∧
      (cond E.ground.μ group).real goodᶜ ≤
        min 1 (min 1 (ε/E.ground.μ.real group)+
          min 1 (∑ c, conditionalRowPrice (d c) (G c) h)) ∧
      ∀ ω ∈ good,
        (p ω+h : WithTop ℝ≥0) < E.ownRangeExit Φ R ω ∧
        (∀ t ∈ Icc (0 : ℝ) (p ω+h : ℝ≥0),
          InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv
            ((E.supportHistory ω).state t)) ∧
        ∀ s ∈ Icc (p ω) (p ω+h), ∀ c,
          |(E.supportHistory ω).driver s c-(E.supportHistory ω).driver (p ω) c| < d c := by
  have := E.ground.probability
  let bad : Set Ω := ⋃ c, {ω | ∃ t ≤ E.horizon,
    d c ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c)
        (E.ownRangeExit Φ R)) (fun ω ↦ τ ω+h) t ω-
      stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c)
        (E.ownRangeExit Φ R)) τ t ω|}
  have hrow := E.ownRangeDuration_sum hΦ R id hτ h hh hknown d G hd hcap
  have heq : group ∩ P ∩ bad = ⋃ c, {ω | ω ∈ group ∩ P ∧ ∃ t ≤ E.horizon,
    d c ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c)
        (E.ownRangeExit Φ R)) (fun ω ↦ τ ω+h) t ω-
      stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c)
        (E.ownRangeExit Φ R)) τ t ω|} := by
    ext ω
    simp only [bad,mem_inter_iff,mem_iUnion,mem_ofPred_eq]
    constructor
    · rintro ⟨ha,c,hc⟩
      exact ⟨c,ha,hc⟩
    · rintro ⟨c,ha,hc⟩
      exact ⟨ha,c,hc⟩
  obtain ⟨good,hgm,hsub,hbad,hbudget⟩ := preparation_future_budget E.ground.μ group P bad
    hg hP hpos hε (Finset.sum_nonneg fun c _ ↦ conditionalRowPrice_nonneg _ _ _)
    ((measureReal_mono inter_subset_right).trans hpre) (by simpa only [heq,id_eq] using hrow)
  refine ⟨good,hgm,hsub,hbudget,?_⟩
  intro ω hω
  have hp := hprep ω (hsub hω)
  apply E.prompt_range_closure B hΦ R hp.1 hp.2.1 (p ω) h hp.2.2.1 hHt hp.2.2.2.1
    past d hallow hp.2.2.2.2 _ hinside
  intro s hs c
  apply lt_of_not_ge
  intro he
  exact hbad hω (mem_iUnion.mpr ⟨c,⟨s,hs,he⟩⟩)

end
end MindFormal.StateExperiment
