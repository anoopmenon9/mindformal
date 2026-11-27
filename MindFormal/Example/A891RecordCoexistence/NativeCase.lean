import MindFormal.Example.A891RecordCoexistence.Instrument
import MindFormal.Example.A891RecordCoexistence.Gain
import MindFormal.Tools.A891RecordCoexistence.SupportLaw

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A891RecordCoexistence.Native
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionSharedEvidence
open scoped NNReal
universe v

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {received : Ω → BinaryReception.World} {hr : Measurable[ℱ 0] received}
  [ℱ.IsRightContinuous]

/-- A source-matching native construction, with all quantities referring
to the same complete OM1 continuation and its literal total record read. -/
structure NativeWitness
    (r : PrimitiveGroup.NativeContinuation (program μ ℱ received hr) hB)
    (L : r.Regulator) (C : BinaryReception) : Prop where
  floor : A674GeneralNoise.FloorOnly (completeProgram L)
  read : (instrument L).read =ᵐ[μ] fun ω ↦ completeReport (received ω)
  law : μ.map (instrument L).read = C.reportLaw
  bill : Page.totalVariation (μ.map (instrument L).read) C.reportLaw = 0
  connected : ConnectedSupport μ (fun ω ↦ ((instrument L).read ω).2.1)
    (fun ω ↦ ((instrument L).read ω).2.2)
  common : ∀ (K : Type v) (f g : Option Bool → K) (U : Ω → K),
    (fun ω ↦ f ((instrument L).read ω).2.1) =ᵐ[μ] U →
    (fun ω ↦ g ((instrument L).read ω).2.2) =ᵐ[μ] U →
    ∃ x, (∀ b, μ {ω | ((instrument L).read ω).2.1 = b} ≠ 0 → f b = x) ∧
      (∀ b, μ {ω | ((instrument L).read ω).2.2 = b} ≠ 0 → g b = x) ∧
      U =ᵐ[μ] fun _ ↦ x
  agreement : (μ.map (instrument L).read).real reportsAgree = 1 - C.disagreement
  correct : (μ.map (instrument L).read).real reportsCorrect =
    (1 - C.leftError) * (1 - C.rightError)
  nonvacuous : 0 < (μ.map (instrument L).read).real reportsOne
  focus : ∀ᵐ ω ∂μ, ∀ a,
    ((completeProgram L).observed.records 1 ω a true).val.val 0 = (0,Sum.inl 0)
  acts : ∀ᵐ ω ∂μ, ∀ a,
    ((completeProgram L).observed.records 1 ω a false).val.val 0 =
      (Timing.latency (label (received ω) a),Sum.inl 0)
  acquisition : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ 1 →
    contrast ((completeProgram L).observed.path a t ω) =
      Timing.level (label (received ω) a) * (1 - Real.exp (-(t : ℝ)))
  gain_moves : 0 < μ.real (originalTube (B := B)) ∧
    ∀ᵐ ω ∂μ, ω ∈ originalTube (B := B) → ∀ a,
      gainAt (completeProgram L) a 1 ω < gainAt (completeProgram L) a 0 ω

/-- The only probabilistic premises are the declared primitive fair-source
reception law and the original Brownian ground. The native continuation,
full writers, both clocks, acquired actions, report support and complete
zero error bill are constructed, not supplied as successful outputs.
The bounded causal world is used only for this existential case. -/
theorem native_case (received : Ω → BinaryReception.World)
    (hr : Measurable[ℱ 0] received) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (C : BinaryReception) (channel : μ.map received = C.law)
    (hd : 0 < C.disagreement) :
    ∃ r : PrimitiveGroup.NativeContinuation (program μ ℱ received hr) hB,
      ∃ L : r.Regulator, NativeWitness r L C := by
  obtain ⟨r, ⟨L⟩⟩ := program_exists received hr hB hnull
  have hl := instrument_law L C channel
  have hz : Page.totalVariation (μ.map (instrument L).read) C.reportLaw = 0 := by
    rw [hl, (Page.totalVariation_attained C.reportLaw C.reportLaw).1]
    exact sub_self _
  have hc := report_law_connected μ (instrument L).read (instrument L).measurable_read C hl hd
  have hb := actual_reports (completeProgram L) (instrument L) C 0 le_rfl hz.le hc
  have hs : ∀ᵐ ω ∂μ, ∀ a, (completeProgram L).observed.path a 0 ω = start.val := r.initial
  have hm : ∀ ω a, 2 ≤ Timing.level (label (received ω) a) := by
    intro ω a
    cases label (received ω) a <;> norm_num [Timing.level]
  have hd1 : C.disagreement < 1 := by
    have hh := C.threshold_gt_half
    simp only [BinaryReception.threshold, lt_min_iff] at hh
    linarith [hh.2]
  refine ⟨r,L,{
    floor := program_floor L
    read := instrument_read L
    law := hl
    bill := hz
    connected := hc
    common := hb.2.1
    agreement := ?_
    correct := ?_
    nonvacuous := hb.2.2 (by linarith)
    focus := instrument_focus L
    acts := complete_first_actions (completeProgram L) (fun _ ↦ rfl)
      (program_floor L) hs (fun ω a ↦ label (received ω) a)
      (fun t ω a ↦ program_input (r := r) t ω a 0) (fun _ _ _ ↦ rfl)
    acquisition := complete_contrast (completeProgram L) (fun _ ↦ rfl)
      (program_floor L) hs (fun ω a ↦ Timing.level (label (received ω) a))
      (fun t ω a ↦ program_input (r := r) t ω a 0)
    gain_moves := native_gain_moves (completeProgram L) (fun _ ↦ rfl)
      (program_floor L) hs (fun ω a ↦ Timing.level (label (received ω) a)) hm
      (fun t ω a ↦ program_input (r := r) t ω a 0) }⟩
  · rw [hl]
    exact (report_reference C).1
  · rw [hl]
    exact (report_reference C).2.1

end
end MindFormal.A891RecordCoexistence.Native
