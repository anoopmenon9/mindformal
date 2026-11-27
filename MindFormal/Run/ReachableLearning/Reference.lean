import MindFormal.Run.FullReferenceEvent
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- PG1.20 / RP1.12 / TX1.10. P: the original experiment E, finite horizon H,
verified evolving reference R, envelope B, attainable input/pulse pairs modes,
stream event, scalar loading/innovation bounds, mismatch function and numerical
budgets. E: hH, ha, hm, hmass, hstart, hd0, hL, hdelta, hroom, hbox, attained,
lip, mismatch_integrable, mismatch_budget, discrepancy and amplitude are the
source's horizon, preparation, coefficient, mode/return and clearance tests.
Only pairs in modes are tested; attained is required only on the charged event.
No bound on the actual state or actual score is assumed. The full drift is
assembledDrift, including both II terms, every III kind/horizon/rate and D4.
The existing full_reference_event supplies the common event and removes the
artificial exit. This adapter derives its local drift condition by subtraction.
The reference's input, focus and entire value bank may change with time. -/
theorem StateExperiment.reachable_reference_event
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    (R : Ω → LearningReference E.mind.drift H)
    (B : Ω → Set (MindState (Fin N) n T Λ))
    (modes : Ω → ℝ → Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) {failure d0 L delta clearance : ℝ}
    (ha : ∀ c, 0 < allowance c) (hm : MeasurableSet stream)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (hstart : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (hd0 : 0 ≤ d0) (hL : 0 ≤ L) (hdelta : 0 ≤ delta)
    (hroom : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance)
    (hbox : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), ∀ s,
      PhysicalMindState s → ‖s-(R ω).path t‖ ≤ clearance → s ∈ B ω)
    (attained : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H,
      ((E.supportHistory ω).input t,(E.supportHistory ω).pulse t) ∈ modes ω t)
    (lip : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s ∈ B ω, PhysicalMindState s → ∀ z ∈ B ω, PhysicalMindState z →
      ‖assembledDrift E.mind.drift uq.1 uq.2 s-
        assembledDrift E.mind.drift uq.1 uq.2 z‖ ≤ L*‖s-z‖)
    (mismatch_integrable : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (mismatch_budget : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      (∫ z in (0 : ℝ)..(t : ℝ), mismatch ω z) ≤ delta)
    (discrepancy : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) ((R ω).path t)-
        assembledDrift E.mind.drift ((R ω).input t) ((R ω).mode t) ((R ω).path t)‖ ≤
          mismatch ω t)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s ∈ B ω, PhysicalMindState s → ∀ c,
      ∑ j, (E.mind.amplitude (s,uq.1,uq.2) c j)^2 ≤ loading c^2) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t : HorizonTime (H : ℝ),
          ‖(E.supportHistory ω).state t-(R ω).path t‖ ≤
            2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) ∧
          ‖(E.supportHistory ω).state t-(R ω).path t‖ < clearance ∧
          (E.supportHistory ω).state t ∈ B ω) ∧
        ∀ t : ℝ≥0, t ≤ H → ∀ c, |(E.supportHistory ω).driver t c| < allowance c := by
  have hc : 0 ≤ clearance := (show 0 ≤ 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) by
    positivity).trans hroom.le
  have href (ω) (hω : ω ∈ stream) (t : HorizonTime (H : ℝ)) : (R ω).path t ∈ B ω :=
    hbox ω hω t _ ((R ω).physical t) (by simpa using hc)
  have drift (ω) (hω : ω ∈ stream) (t : HorizonTime (H : ℝ))
      (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s)
      (ht : ‖s-(R ω).path t‖ ≤ clearance) :
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s-
        learningForcing E.mind.drift H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t := by
    dsimp only [learningForcing]
    rw [show (R ω).path.IccExtend H.coe_nonneg t = (R ω).path t from
      Set.IccExtend_val H.coe_nonneg (R ω).path t]
    exact (norm_sub_le_norm_sub_add_norm_sub _
      (assembledDrift E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) ((R ω).path t)) _).trans
      (add_le_add (lip ω hω t t.property _ (attained ω hω t t.property)
        s (hbox ω hω t s hs ht) hs _ (href ω hω t) ((R ω).physical t))
        (discrepancy ω hω t))
  obtain ⟨good,hgm,hsub,hp,hg⟩ := E.full_reference_event H hH R stream allowance loading
    mismatch ha hm hmass hstart hd0 hL hdelta mismatch_integrable mismatch_budget drift
    (fun ω hω t s hs ht c ↦ amplitude ω hω t t.property _ (attained ω hω t t.property)
      s (hbox ω hω t s hs ht) hs c) hroom
  refine ⟨good,hgm,hsub,hp,fun ω hω ↦ ⟨(hg ω hω).1,?_,(hg ω hω).2.2⟩⟩
  intro t
  exact ⟨((hg ω hω).2.1 t).1,((hg ω hω).2.1 t).2,
    hbox ω (hsub hω) t _ ((E.supportHistory ω).realPath t).property
      ((hg ω hω).2.1 t).2.le⟩

end
end MindFormal
