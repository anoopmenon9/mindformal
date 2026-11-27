import MindFormal.Chapters.Ch16.MarketMeasurable
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal.MarketReplay
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable firstSpace
attribute [local irreducible] replay replayFuel budget nextIndex

variable {A Price : Type} {N : A → ℕ}
  [Fintype A] [Nonempty A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [Finite Price] [MeasurableSpace Price] [MeasurableSingletonClass Price]
  {Ω : Type*} [MeasurableSpace Ω]
  {n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

/-- The market's ordinary memory is restricted to pending valid phases.
The subtype retains only stream memory, ledger and phase, with no replay trace. -/
abbrev ValidMemory (M A : Type) (N : A → ℕ) (Price : Type) (deadline minimum : ℝ≥0) :=
  {m : Memory M A N Price // PhaseValid deadline minimum m.2.2}

section Construction
variable (stream : HomogeneousGroupWorld I G) (deadline minimum : ℝ≥0)
  (hd : 0 < deadline) (hm : 0 < minimum)
  (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
  (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
    stream.world.Memory × Bilateral.Ledger A × Plan A Price)
  (hj : ∀ s l p, PlanValid deadline minimum (jump s l p).2.2)

/-- The actual market advance is the proved replay on its invariant subtype. -/
def marketAdvance (m : ValidMemory stream.world.Memory A N Price deadline minimum)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) :
    ValidMemory stream.world.Memory A N Price deadline minimum :=
  ⟨replay stream deadline minimum price accept jump m.val w t h,
    replay_valid stream deadline minimum hd hm price accept jump hj m.val m.property w t h⟩

omit [Nonempty A] in
/-- Measurability of the market advance follows from the replay construction. -/
theorem marketAdvance_measurable
    (hjump : Measurable (fun p : Memory stream.world.Memory A N Price ↦
      jump p.1 p.2.1 p.2.2)) : Measurable (fun p :
      ((ValidMemory stream.world.Memory A N Price deadline minimum ×
        (J ⊕ stream.world.Private → C(ℝ≥0, ℝ))) × FiniteClocks.Histories A N) × ℝ≥0 ↦
      marketAdvance stream deadline minimum hd hm price accept jump hj p.1.1.1 p.1.1.2 p.2
        (fun a ↦ (p.1.2 a).val)) := by
  apply Measurable.subtype_mk
  exact (replay_measurable stream deadline minimum price accept jump hjump).comp
    ((((measurable_subtype_coe.comp measurable_fst.fst.fst).prodMk
      measurable_fst.fst.snd).prodMk measurable_fst.snd).prodMk measurable_snd)

/-- 18.11: the market is a member of the existing homogeneous class.
All replay, class and world laws are proved. The premises are precisely the
stream, positive lengths, valid measurable jump, initial data known at zero,
and the bounded measurable nonnegative sensed input read. -/
def market
    (hjump : Measurable (fun p : Memory stream.world.Memory A N Price ↦
      jump p.1 p.2.1 p.2.2))
    (initialLedger : Ω → Bilateral.Ledger A)
    (initialPhase : Ω → Phase A N Price)
    (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger)
    (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
    (initial_valid : ∀ ω, PhaseValid deadline minimum (initialPhase ω))
    (read : ValidMemory stream.world.Memory A N Price deadline minimum →
      (a : A) → Fin (N a) → ℝ)
    (read_measurable : Measurable read)
    (read_bound : ∀ a, ∃ U : ℝ, 0 ≤ U ∧ ∀ m, ‖read m a‖ ≤ U)
    (read_positive : ∀ m a, 0 ≤ read m a)
    (read_supported : ∀ m a i, i ∉ (I a).sensed → read m a i = 0) :
    HomogeneousGroupWorld I G where
  world := {
    Memory := ValidMemory stream.world.Memory A N Price deadline minimum
    memorySpace := inferInstance
    Private := stream.world.Private
    privateFinite := inferInstance
    privateSource := stream.world.privateSource
    sourceLaw := stream.world.sourceLaw
    initial := fun ω ↦ ⟨(stream.world.initial ω, initialLedger ω, initialPhase ω), initial_valid ω⟩
    initial_measurable :=
      (stream.world.initial_measurable.prodMk
        (ledger_measurable.prodMk phase_measurable)).subtype_mk
    emit := fun t h m w ↦ read (marketAdvance stream deadline minimum hd hm price accept jump hj
      m w t h)
    emit_joint := by
      intro a
      let X := ((ValidMemory stream.world.Memory A N Price deadline minimum ×
        (J ⊕ stream.world.Private → C(ℝ≥0, ℝ))) × FiniteClocks.Histories A N) × ℝ≥0
      let past : X → FiniteClocks.Histories A N := fun p b ↦
        ⟨actionPast p.2 (p.1.2 b).val, actionPast_chronological (p.1.2 b).property p.2⟩
      have hpast : Measurable past := by
        apply Measurable.of_eval
        intro b
        exact (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp measurable_snd).prodMk
            (measurable_subtype_coe.comp
              ((measurable_pi_apply b).comp measurable_fst.snd)))).subtype_mk
      exact ((measurable_pi_apply a).comp read_measurable).comp
        ((marketAdvance_measurable stream deadline minimum hd hm price accept jump hj hjump).comp
          ((measurable_fst.fst.prodMk hpast).prodMk measurable_snd))
    bound := by
      intro m w h a H
      obtain ⟨U, hU, hu⟩ := read_bound a
      exact ⟨U, hU, fun _ _ ↦ hu _⟩
    positive := by intro m w h a t; exact read_positive _ a
    supported := by intro m w h a t i hi; exact read_supported _ a i hi }
  advance := marketAdvance stream deadline minimum hd hm price accept jump hj
  read := read
  advance_joint := marketAdvance_measurable stream deadline minimum hd hm price accept jump hj hjump
  zero := by
    intro m w hw
    apply Subtype.ext
    exact replay_zero stream deadline minimum price accept jump m.val m.property w hw
  source_prefix := by
    intro m w t h
    apply Subtype.ext
    exact replay_source_prefix stream deadline minimum price accept jump m.val w t h
  emit_read := by intros; rfl
  compose := by
    intro m w c t past future hcut
    apply Subtype.ext
    exact replay_compose stream deadline minimum hd hm price accept jump hj
      m.val m.property w c t past future hcut

end Construction
end
end MindFormal.MarketReplay
