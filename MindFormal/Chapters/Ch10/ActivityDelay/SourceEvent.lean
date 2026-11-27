import MindFormal.Chapters.Ch10.ActivityDelay.Reference
import MindFormal.Run.FullReferenceEvent
set_option linter.style.header false
set_option linter.style.whitespace false

/-! LG1.9 with the COMPLETE own-noise/full-reference error transfer.
Every primitive certificate is retained from full_reference_event. No path
closeness, probability or desired verdict is supplied as a hypothesis.
-/
namespace MindFormal.Logic.ActivityDelay
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

theorem source_delay_event
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    {refData : MindDriftData (Fin N) n T Λ}
    (R : Ω → LearningReference refData H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance : ℝ}
    (h_allowance : ∀ c, 0 < allowance c)
    (h_stream : MeasurableSet stream) {failure : ℝ}
    (h_mass : 1-failure ≤ E.ground.μ.real stream)
    (h_start : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (h_d0 : 0 ≤ d0) (h_L : 0 ≤ L) (h_delta : 0 ≤ delta)
    (h_mismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (h_budget : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      (∫ z in (0 : ℝ)..(t : ℝ), mismatch ω z) ≤ delta)
    (h_drift : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        learningForcing refData H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (h_loading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (h_clearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance)
    {γ : ℝ} (hγ : 0 < γ)
    (hsmall : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < γ) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (E.own.data.toPhysicalNoiseData.Good ω ∧
          (∀ t : HorizonTime (H : ℝ),
            ‖(E.supportHistory ω).state t-(R ω).path t‖ ≤
              2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) ∧
            ‖(E.supportHistory ω).state t-(R ω).path t‖ < clearance) ∧
          ∀ t : ℝ≥0, t ≤ H → ∀ c,
            |(E.supportHistory ω).driver t c| < allowance c) ∧
        ∀ (i : Fin N) (a : ℝ) (t : HorizonTime (H : ℝ)), 0 ≤ a → a ≤ t →
          ∀ α X : ℝ,
          ((R ω).path.IccExtend H.coe_nonneg a (.inr (.inl i)) ≤ X →
            (∀ s ∈ Ioc a (t : ℝ), (R ω).target i s ≤ α-2*γ) →
            delay refData.activity.ν (X-α+2*γ) γ ≤ (t : ℝ)-a →
            mindActivity ((E.supportHistory ω).state t) i < α) ∧
          ((∀ s ∈ Ioc a (t : ℝ), α+2*γ ≤ (R ω).target i s) →
            delay refData.activity.ν
              (α+2*γ-(R ω).path.IccExtend H.coe_nonneg a (.inr (.inl i))) γ ≤ (t : ℝ)-a →
            α < mindActivity ((E.supportHistory ω).state t) i) := by
  obtain ⟨good,hm,hs,hp,hg⟩ := E.full_reference_event H hH R stream allowance loading
    mismatch h_allowance h_stream h_mass h_start h_d0 h_L h_delta h_mismatch h_budget
    h_drift h_loading h_clearance
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ⟨hg ω hω,?_⟩⟩
  intro i a t ha hat α X
  have hc : |mindActivity ((E.supportHistory ω).state t) i-
      (R ω).path t (.inr (.inl i))| ≤
      2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,mindActivity] using
      (norm_le_pi_norm ((E.supportHistory ω).state t-(R ω).path t) (.inr (.inl i))).trans
        ((hg ω hω).2.1 t).1
  have he : (R ω).path.IccExtend H.coe_nonneg (t : ℝ) (.inr (.inl i)) =
      (R ω).path t (.inr (.inl i)) := by
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
  constructor
  · intro hx henv hd
    have hb := reference_falling (R ω) i ha hat t.property.2 hγ hx henv hd
    rw [he] at hb
    linarith [(abs_le.mp hc).2]
  · intro henv hd
    have hb := reference_rising (R ω) i ha hat t.property.2 hγ henv hd
    rw [he] at hb
    linarith [(abs_le.mp hc).1]

end
end MindFormal.Logic.ActivityDelay
