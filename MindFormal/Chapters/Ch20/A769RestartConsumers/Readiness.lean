import MindFormal.Run.A769RestartConsumers.Reads
import MindTag

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! 24.10.23–28: RD6.2's inner quantities are the complete-history native
continuation chances at the actual onset state.

Each arm of the readiness experiment is a complete native experiment `E` with
its common preparation before the onset `σ` and its probe's continuation
specification after it: the changed arm for answers, the control arm for
false interpretations. At the onset L759's restart (`cut_edge`) identifies the
conditional law of the whole continuation given all onset information. -/

namespace MindFormal.A769RestartConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
open scoped NNReal ENNReal

variable {A J : Type*} [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {Zw Ξ Rec : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 24.10.23; L769. P: the changed arm of a readiness experiment, any complete
native experiment `E` on its finite original Brownian ground with EQUATIONS'
activity-only zero floor (`FloorOnly`; signed uncapped links and values, both
writers, every value kind, D4, pool, pulses and both IV/V releases moving),
its preannounced finite stopping onset `σ` (a fixed finite time or a bounded
stopping time included), the tested member `a`, RD1.1's fixed calibrated
cue/implication/output list `Q` with its bar and clearance, and any deadline
`H`. H (printed): the arm's complete continuation specification at the onset,
L759's world specification at one cut (`CutWorld`: the translated world is
one response `world` of the complete onset state, the world's data and the
strict-past acts, every request made before onset kept; the world's data
have the supplied regular conditional law `law` given everything at onset and
the future innovations) and its admitted continuation, L759's coupling
`WellPosed`. C: the answer event is exactly the original run's RD1.1 answer
read over `[σ, σ + H]` on the original V record, a mark exactly at onset
counted as a response, and is measurable; its conditional chance given ALL
onset information `ℱ_σ` is almost surely the fresh-source continuation chance
at the actual complete onset state (every mind's W, x, v, r, both remaining
releases, live pulses, and the world's retained state); the history-kernel
form holds on every onset event; and that chance is explicitly fresh
innovations of the standard Wiener law, the world's data by `law` given that
state and those innovations, then the coupling's response. No Markov reduction
to (W, x, v, r), independent world redraw or reset is assumed. -/
@[clause "24.10" 23]
theorem result_24_10_23_L769
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (world : WorldResponse A N n V Λ Zw Ξ)
    (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ) [IsMarkovKernel law]
    (W : CutWorld hB E hσ world law)
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    (hm : E.observed.member = memb) (I : Instrument A N n V Λ Zw Ξ Rec)
    (P : WellPosed hB memb world I)
    (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) (H : ℝ≥0) :
    let R := answered (cutObserved E.observed hσ) a Q bar clearance H
    let ρ := fun z ↦ (continuation law P z).real (answerSet a Q bar clearance H)
    (∀ ω, ω ∈ R ↔ Readiness.answerRead (fun t i ↦ mindActivity (E.observed.path a t.toNNReal ω) i)
        (fun k ↦ (E.observed.records (σ ω + H) ω a false).val.val k) Q bar clearance (σ ω)
        (σ ω + H)) ∧
      MeasurableSet R ∧
      μ[R.indicator (fun _ ↦ (1 : ℝ)) | hσ.measurableSpace] =ᵐ[μ] (fun ω ↦ ρ (prepared W ω)) ∧
      EdgeLaw hσ.measurableSpace μ (prepared W) (contRecord (cutObserved E.observed hσ))
        (continuation law P) ∧
      ∀ z, ρ z = (∫⁻ w, law (z, w) {ξ | (P.response (z, (w, ξ))).1 ∈
        answerSet a Q bar clearance H} ∂(freshSources J)).toReal := by
  intro R ρ
  have hS := answerSet_measurable (N := N) (n := n) (V := V) (Λ := Λ) a Q bar clearance H
  have hR : R = contRecord (cutObserved E.observed hσ) ⁻¹' answerSet a Q bar clearance H :=
    (answered_record _ a Q bar clearance H).symm
  refine ⟨fun ω ↦ answered_cut_iff E.observed hσ a Q bar clearance H ω, ?_, ?_,
    cut_edge floor W hm P, fun z ↦ ?_⟩
  · rw [hR]
    exact contRecord_measurable _ hS
  · rw [hR]
    exact cut_conditional floor W hm P hS
  · simp only [ρ, Measure.real]
    rw [continuation_apply P z hS]

/-- 24.10.24; L769. P, H: as 24.10.23 (the changed arm, its onset, its
complete continuation specification and coupling, the tested member,
instrument and deadline). C: RD6.2's answer decomposition: the arm's
timely-answer chance is the fresh-source continuation chance integrated over
the ACTUAL law of the complete onset state, which the common preparation
generates before the arms differ; it is the expectation of the conditional
chance given all onset information; and it is the expectation of the
continuation chance at the actual onset state. Acquisition failures stay in
the mixture; no prior on changes, chosen preparation, product of prepared
coordinates or independence of acquired relations, values, clocks, requests or
world history is introduced. -/
@[clause "24.10" 24]
theorem result_24_10_24_L769
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (world : WorldResponse A N n V Λ Zw Ξ)
    (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ) [IsMarkovKernel law]
    (W : CutWorld hB E hσ world law)
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    (hm : E.observed.member = memb) (I : Instrument A N n V Λ Zw Ξ Rec)
    (P : WellPosed hB memb world I)
    (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) (H : ℝ≥0) :
    let R := answered (cutObserved E.observed hσ) a Q bar clearance H
    let ρ := fun z ↦ (continuation law P z).real (answerSet a Q bar clearance H)
    μ.real R = ∫ z, ρ z ∂(μ.map (prepared W)) ∧
      μ.real R = ∫ ω, μ[R.indicator (fun _ ↦ (1 : ℝ)) | hσ.measurableSpace] ω ∂μ ∧
      μ.real R = ∫ ω, ρ (prepared W ω) ∂μ := by
  intro R ρ
  have hS := answerSet_measurable (N := N) (n := n) (V := V) (Λ := Λ) a Q bar clearance H
  have hR : R = contRecord (cutObserved E.observed hσ) ⁻¹' answerSet a Q bar clearance H :=
    (answered_record _ a Q bar clearance H).symm
  have hRm : MeasurableSet R := hR ▸ contRecord_measurable _ hS
  have hZm : Measurable (prepared W) := (prepared_known W).mono hσ.measurableSpace_le le_rfl
  have hmix : μ.real R = ∫ z, ρ z ∂(μ.map (prepared W)) := hR ▸ cut_mixture floor W hm P hS
  refine ⟨hmix, ?_, ?_⟩
  · rw [integral_condExp hσ.measurableSpace_le, integral_indicator hRm, setIntegral_const,
      smul_eq_mul, mul_one]
  · rw [hmix]
    exact integral_map hZm.aemeasurable
      (Kernel.measurable_coe _ hS).ennreal_toReal.aestronglyMeasurable

/-- 24.10.25; L769. P, H: as 24.10.23. C: when the arm's complete entering
preparation is fixed, its complete onset state almost surely one admitted
state `z` (every mind's state, releases, pulses and the world's retained
state, pending requests included), the timely-answer chance reduces to the
single native continuation chance at `z`, RD21.1's, computed from the same
supplied conditional world and coupling, and the conditional chance given all
onset information is almost surely that constant. The kernel is computed at
every state, so `z` is read directly, not as another marginal's conditional
version at a null history. -/
@[clause "24.10" 25]
theorem result_24_10_25_L769
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (world : WorldResponse A N n V Λ Zw Ξ)
    (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ) [IsMarkovKernel law]
    (W : CutWorld hB E hσ world law)
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    (hm : E.observed.member = memb) (I : Instrument A N n V Λ Zw Ξ Rec)
    (P : WellPosed hB memb world I)
    (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) (H : ℝ≥0) :
    let R := answered (cutObserved E.observed hσ) a Q bar clearance H
    let ρ := fun z ↦ (continuation law P z).real (answerSet a Q bar clearance H)
    ∀ z, (∀ᵐ ω ∂μ, prepared W ω = z) →
      μ.real R = ρ z ∧
        μ[R.indicator (fun _ ↦ (1 : ℝ)) | hσ.measurableSpace] =ᵐ[μ] fun _ ↦ ρ z := by
  intro R ρ z hz
  have hS := answerSet_measurable (N := N) (n := n) (V := V) (Λ := Λ) a Q bar clearance H
  have hR : R = contRecord (cutObserved E.observed hσ) ⁻¹' answerSet a Q bar clearance H :=
    (answered_record _ a Q bar clearance H).symm
  refine ⟨hR ▸ cut_fixed floor W hm P hS z hz, ?_⟩
  rw [hR]
  filter_upwards [cut_conditional floor W hm P hS, hz] with ω h1 h2
  rw [h1, h2]

/-- 24.10.26; L769. P: the control arm of a readiness experiment, any complete
native experiment `E` on its finite original Brownian ground with EQUATIONS'
activity-only zero floor, its preannounced finite stopping onset `σ` (the
same announced rule as the changed arm), the tested member `a`, RD1.1's
calibrated list `Q`, bar, clearance and deadline `H`. H (printed): the control
arm's complete continuation specification at the onset (`CutWorld`, with
every pre-onset request kept and the supplied regular conditional law of the
world's data) and its coupling `WellPosed`. C: the false-interpretation event
is exactly the original run's RD1.1 concurrent cue/implication read over
`[σ, σ + H]`, and is measurable; its conditional chance given ALL onset
information is almost surely the fresh-source control continuation chance at
the actual complete onset state; the history-kernel form holds on every onset
event; and that chance is explicitly fresh standard Wiener innovations, the
world's data by `law`, then the coupling's response. No Markov reduction,
independent world redraw or reset is assumed. -/
@[clause "24.10" 26]
theorem result_24_10_26_L769
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (world : WorldResponse A N n V Λ Zw Ξ)
    (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ) [IsMarkovKernel law]
    (W : CutWorld hB E hσ world law)
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    (hm : E.observed.member = memb) (I : Instrument A N n V Λ Zw Ξ Rec)
    (P : WellPosed hB memb world I)
    (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) (H : ℝ≥0) :
    let F := interpreted (cutObserved E.observed hσ) a Q bar clearance H
    let ρ := fun z ↦ (continuation law P z).real (interpretationSet a Q bar clearance H)
    (∀ ω, ω ∈ F ↔ Readiness.understandingRead
        (fun t i ↦ mindActivity (E.observed.path a t.toNNReal ω) i) Q bar clearance (σ ω)
        (σ ω + H)) ∧
      MeasurableSet F ∧
      μ[F.indicator (fun _ ↦ (1 : ℝ)) | hσ.measurableSpace] =ᵐ[μ] (fun ω ↦ ρ (prepared W ω)) ∧
      EdgeLaw hσ.measurableSpace μ (prepared W) (contRecord (cutObserved E.observed hσ))
        (continuation law P) ∧
      ∀ z, ρ z = (∫⁻ w, law (z, w) {ξ | (P.response (z, (w, ξ))).1 ∈
        interpretationSet a Q bar clearance H} ∂(freshSources J)).toReal := by
  intro F ρ
  have hS := interpretationSet_measurable (N := N) (n := n) (V := V) (Λ := Λ) a Q bar
    clearance H
  have hF : F = contRecord (cutObserved E.observed hσ) ⁻¹' interpretationSet a Q bar clearance H :=
    (interpreted_record _ a Q bar clearance H).symm
  refine ⟨fun ω ↦ interpreted_cut_iff E.observed hσ a Q bar clearance H ω, ?_, ?_,
    cut_edge floor W hm P, fun z ↦ ?_⟩
  · rw [hF]
    exact contRecord_measurable _ hS
  · rw [hF]
    exact cut_conditional floor W hm P hS
  · simp only [ρ, Measure.real]
    rw [continuation_apply P z hS]

/-- 24.10.27; L769. P, H: as 24.10.26 (the control arm). C: the control half
of RD6.2: the false-interpretation chance is the fresh-source control
continuation chance integrated over the ACTUAL law of the complete onset
state, generated by the common preparation; it is the expectation of the
conditional chance given all onset information, and of the continuation
chance at the actual onset state. No independence of acquired relations,
values, clocks, outstanding requests or world history is introduced. -/
@[clause "24.10" 27]
theorem result_24_10_27_L769
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (world : WorldResponse A N n V Λ Zw Ξ)
    (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ) [IsMarkovKernel law]
    (W : CutWorld hB E hσ world law)
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    (hm : E.observed.member = memb) (I : Instrument A N n V Λ Zw Ξ Rec)
    (P : WellPosed hB memb world I)
    (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) (H : ℝ≥0) :
    let F := interpreted (cutObserved E.observed hσ) a Q bar clearance H
    let ρ := fun z ↦ (continuation law P z).real (interpretationSet a Q bar clearance H)
    μ.real F = ∫ z, ρ z ∂(μ.map (prepared W)) ∧
      μ.real F = ∫ ω, μ[F.indicator (fun _ ↦ (1 : ℝ)) | hσ.measurableSpace] ω ∂μ ∧
      μ.real F = ∫ ω, ρ (prepared W ω) ∂μ := by
  intro F ρ
  have hS := interpretationSet_measurable (N := N) (n := n) (V := V) (Λ := Λ) a Q bar
    clearance H
  have hF : F = contRecord (cutObserved E.observed hσ) ⁻¹' interpretationSet a Q bar clearance H :=
    (interpreted_record _ a Q bar clearance H).symm
  have hFm : MeasurableSet F := hF ▸ contRecord_measurable _ hS
  have hZm : Measurable (prepared W) := (prepared_known W).mono hσ.measurableSpace_le le_rfl
  have hmix : μ.real F = ∫ z, ρ z ∂(μ.map (prepared W)) := hF ▸ cut_mixture floor W hm P hS
  refine ⟨hmix, ?_, ?_⟩
  · rw [integral_condExp hσ.measurableSpace_le, integral_indicator hFm, setIntegral_const,
      smul_eq_mul, mul_one]
  · rw [hmix]
    exact integral_map hZm.aemeasurable
      (Kernel.measurable_coe _ hS).ennreal_toReal.aestronglyMeasurable

/-- 24.10.28; L769. P, H: as 24.10.26 (the control arm). C: for a fixed
specified complete entering preparation, the complete onset state almost
surely one admitted state `z`, the false-interpretation chance reduces to the
single native control continuation chance at `z`, RD21.1's, from the same
supplied conditional world and coupling, and the conditional chance given all
onset information is almost surely that constant; `z` is read in the computed
kernel, not as another marginal's version at a null history. -/
@[clause "24.10" 28]
theorem result_24_10_28_L769
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (world : WorldResponse A N n V Λ Zw Ξ)
    (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ) [IsMarkovKernel law]
    (W : CutWorld hB E hσ world law)
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    (hm : E.observed.member = memb) (I : Instrument A N n V Λ Zw Ξ Rec)
    (P : WellPosed hB memb world I)
    (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) (H : ℝ≥0) :
    let F := interpreted (cutObserved E.observed hσ) a Q bar clearance H
    let ρ := fun z ↦ (continuation law P z).real (interpretationSet a Q bar clearance H)
    ∀ z, (∀ᵐ ω ∂μ, prepared W ω = z) →
      μ.real F = ρ z ∧
        μ[F.indicator (fun _ ↦ (1 : ℝ)) | hσ.measurableSpace] =ᵐ[μ] fun _ ↦ ρ z := by
  intro F ρ z hz
  have hS := interpretationSet_measurable (N := N) (n := n) (V := V) (Λ := Λ) a Q bar
    clearance H
  have hF : F = contRecord (cutObserved E.observed hσ) ⁻¹' interpretationSet a Q bar clearance H :=
    (interpreted_record _ a Q bar clearance H).symm
  refine ⟨hF ▸ cut_fixed floor W hm P hS z hz, ?_⟩
  rw [hF]
  filter_upwards [cut_conditional floor W hm P hS, hz] with ω h1 h2
  rw [h1, h2]

end
end MindFormal.A769RestartConsumers
