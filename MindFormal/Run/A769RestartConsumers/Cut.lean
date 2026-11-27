import MindFormal.Run.A759CompleteRestart.Restart
import MindFormal.Tools.A769RestartConsumers.Wiener

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The complete-history restart at one finite stopping cut.

This is L759's restart (`A759CompleteRestart.restart_chain`) read at a single
cut, for consumers that cut a native experiment once: at the end of a
training protocol, or at a readiness onset. It uses L759's contract unchanged:
the cut continuation is a native continuation (`actual_cutNative`), and the
measurably pathwise well-posed coupling `WellPosed` gives it as one response
of the complete retained state, the future innovations and the world's data.

Takes:
* a complete native experiment `E` on a finite original Brownian ground, with
  the equations' activity-only zero floor (`FloorOnly`);
* a finite stopping cut `σ`;
* the subsequent world specified at the cut (`CutWorld`): the translated world
  program is one response `world` of the complete retained state (every
  mind's state, both remaining releases, live pulses, and the world's own
  retained state: pending requests, history, calendar phase), of the world's
  data and of the strict-past acts; the conditional law of those data given
  everything at the cut and the future innovations is one kernel `law`. This
  is the regular conditional distribution the source supplies; no
  homogeneity across cuts is needed for one cut;
* the coupling `WellPosed` of the instance and that world.

Provides (proved): the conditional law of the complete continuation record
given everything at the cut is one computed kernel read at the actual
retained state (`cut_edge`): fresh innovations with the standard Wiener law
of the finite source set (independent of the past by strong Markov), the
world's data by `law`, then the coupling's response. Hence the record law is
that kernel mixed over the retained-state law, every conditional chance given
the cut information is the kernel's chance at the actual retained state, and
a fixed retained state gives the kernel's chance at that state. -/

namespace MindFormal.A769RestartConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}
  {Zw Ξ Rec : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec]

/-- A causal world response after a cut: from the complete retained state,
the world's data and the strict-past acts, the input to every mind. -/
abbrev WorldResponse (A : Type*) [Fintype A] (N n : A → ℕ) (V Λ : A → Type*)
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] (Zw Ξ : Type*) :=
  ℝ≥0 → MindsEntering A N n V Λ × Zw → Ξ →
    ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N

variable (hB : BrownianFiltration μ ℱ B)
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))

/-- The subsequent world specified at the cut `σ`, with response `world` and
conditional data law `law`. The world's retained state is known at the cut;
its data keep any dependence on the past (through the retained state) and on
the future innovations that `law` states. -/
structure CutWorld (world : WorldResponse A N n V Λ Zw Ξ)
    (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ) where
  state : Ω → Zw
  state_known : Measurable[hσ.measurableSpace] state
  data : Ω → Ξ
  data_measurable : Measurable data
  actual : ∀ t h ω, cutEmit E.observed E.receipts σ t h ω =
    world t (entering (cutObserved E.observed hσ) ω, state ω) (data ω) h
  conditional : EdgeLaw hσ.measurableSpace μ
    (fun ω ↦ ((entering (cutObserved E.observed hσ) ω, state ω),
      BrownianFiltration.futureAt B σ ω)) data law

variable {hB E hσ}
variable {world : WorldResponse A N n V Λ Zw Ξ}
  {law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ}

/-- The complete retained state at the cut: every mind's state, both remaining
releases, live pulses, and the world's retained state. -/
def prepared (W : CutWorld hB E hσ world law) (ω : Ω) : MindsEntering A N n V Λ × Zw :=
  (entering (cutObserved E.observed hσ) ω, W.state ω)

omit [Fintype J] in
theorem prepared_known (W : CutWorld hB E hσ world law) :
    Measurable[hσ.measurableSpace] (prepared W) := by
  have he := entering_measurable (cutObserved E.observed hσ)
  rw [cutFiltration_zero] at he
  exact Measurable.prodMk he W.state_known

/-- The fresh-continuation kernel of a response `F`: fresh innovations with
the standard Wiener law of the finite source set, the world's data by `law`
given the retained state and those innovations, then `F`. -/
def freshKernel (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ) {R : Type*}
    [MeasurableSpace R] (F : (MindsEntering A N n V Λ × Zw) × (Sources J × Ξ) → R) :
    Kernel (MindsEntering A N n V Λ × Zw) R :=
  respond (Kernel.const _ (freshSources J) ⊗ₖ law) F

/-- The continuation kernel of the coupling `P`: from a complete retained
state, the law of the complete continuation record. -/
def continuation (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ)
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {I : Instrument A N n V Λ Zw Ξ Rec} (P : WellPosed hB memb world I) :
    Kernel (MindsEntering A N n V Λ × Zw) (ContRecord A N n V Λ) :=
  freshKernel law (fun p ↦ (P.response p).1)

instance continuation_markov [IsMarkovKernel law]
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {I : Instrument A N n V Λ Zw Ξ Rec} (P : WellPosed hB memb world I) :
    IsMarkovKernel (continuation law P) :=
  respond_markov _ P.measurable.fst

/-- The continuation kernel's chance of a record event, explicitly: fresh
innovations with the standard Wiener law, the world's data by `law` given the
retained state and those innovations, then the coupling's response. -/
theorem continuation_apply [IsMarkovKernel law]
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {I : Instrument A N n V Λ Zw Ξ Rec} (P : WellPosed hB memb world I)
    (z : MindsEntering A N n V Λ × Zw) {S : Set (ContRecord A N n V Λ)} (hS : MeasurableSet S) :
    continuation law P z S =
      ∫⁻ w, law (z, w) {ξ | (P.response (z, (w, ξ))).1 ∈ S} ∂(freshSources J) := by
  have hF : Measurable fun p : (MindsEntering A N n V Λ × Zw) × (Sources J × Ξ) ↦
      (P.response p).1 := P.measurable.fst
  have hz : Measurable fun y : Sources J × Ξ ↦ (P.response (z, y)).1 :=
    hF.comp measurable_prodMk_left
  rw [continuation, freshKernel, respond_apply _ hF, Measure.map_apply hz hS,
    Kernel.compProd_apply (hz hS), Kernel.const_apply]
  rfl

/-- The continuation kernel depends only on the source set, the data law and
the coupling's response. -/
theorem continuation_eq
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {ℱ' : Filtration ℝ≥0 mΩ'}
    {B' : J → ℝ≥0 → Ω' → ℝ} {hB' : BrownianFiltration μ' ℱ' B'}
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {I : Instrument A N n V Λ Zw Ξ Rec} (P : WellPosed hB memb world I)
    (P' : WellPosed hB' memb world I) (h : P.response = P'.response) :
    continuation law P = continuation law P' := by
  unfold continuation
  rw [h]

/-- The complete-history restart at one cut: the conditional law of the
complete continuation record given everything at the cut is the continuation
kernel read at the actual complete retained state. -/
theorem cut_edge (floor : A674GeneralNoise.FloorOnly E) (W : CutWorld hB E hσ world law)
    [IsMarkovKernel law] {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    (hm : E.observed.member = memb) {I : Instrument A N n V Λ Zw Ξ Rec}
    (P : WellPosed hB memb world I) :
    EdgeLaw hσ.measurableSpace μ (prepared W) (contRecord (cutObserved E.observed hσ))
      (continuation law P) := by
  have hG := hσ.measurableSpace_le
  have hZ := prepared_known W
  have hZm : Measurable (prepared W) := hZ.mono hG le_rfl
  -- the future innovations, through a measurable version
  have hfa := hB.aemeasurable_futureAt hσ
  set β := hfa.mk _ with hβdef
  have hβ : Measurable β := hfa.measurable_mk
  have hβe : BrownianFiltration.futureAt B σ =ᵐ[μ] β := hfa.ae_eq_mk
  have hind := indep_comap_congr_ae hβe (hB.futureAt_indep hσ)
  have hlawβ : μ.map β = freshSources J := by
    rw [← Measure.map_congr hβe, hB.map_futureAt_eq_paths hσ]
    exact paths_law hB
  have h1 : EdgeLaw hσ.measurableSpace μ (prepared W) β
      (Kernel.const _ (freshSources J)) := by
    rw [← hlawβ]
    exact EdgeLaw.of_indep hG hZ hβ hind
  have h2 : EdgeLaw hσ.measurableSpace μ (fun ω ↦ (prepared W ω, β ω)) W.data law :=
    W.conditional.congr_ae_left (by
      filter_upwards [hβe] with ω hω
      simp only [prepared, hω])
  have h3 := h1.compose hZm hβ W.data_measurable h2
  have h4 := h3.respond hZm (hβ.prodMk W.data_measurable) P.measurable.fst
  refine h4.congr_ae ?_
  -- identification of the actual continuation record with the response
  have hnat : CutNative hB memb hσ (cutObserved E.observed hσ)
      (fun t h ω ↦ world t (prepared W ω) (W.data ω) h) := by
    have h := actual_cutNative hB E floor hσ
    have he : cutEmit E.observed E.receipts σ =
        fun t h ω ↦ world t (prepared W ω) (W.data ω) h := by
      funext t h ω
      exact W.actual t h ω
    rw [he] at h
    exact ⟨h.member.trans hm, h.equations, h.floor, h.receipts⟩
  have hwp := P.unique σ hσ (cutObserved E.observed hσ) (prepared W) W.data hZ
    W.data_measurable (fun _ ↦ rfl) hnat
  filter_upwards [hwp, hβe] with ω hw hb
  rw [← hb]
  exact (congrArg Prod.fst hw).symm

section Consequences
variable (floor : A674GeneralNoise.FloorOnly E) (W : CutWorld hB E hσ world law)
  [IsMarkovKernel law] {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
  (hm : E.observed.member = memb) {I : Instrument A N n V Λ Zw Ξ Rec}
  (P : WellPosed hB memb world I)
include floor hm

/-- The joint law of the complete retained state and the continuation record. -/
theorem cut_joint :
    μ.map (fun ω ↦ (prepared W ω, contRecord (cutObserved E.observed hσ) ω)) =
      (μ.map (prepared W)) ⊗ₘ continuation law P :=
  (cut_edge floor W hm P).joint

/-- The law of the continuation record is the continuation kernel mixed over
the actual law of the complete retained state. -/
theorem cut_record_law :
    μ.map (contRecord (cutObserved E.observed hσ)) =
      continuation law P ∘ₘ μ.map (prepared W) := by
  have hZm : Measurable (prepared W) := (prepared_known W).mono hσ.measurableSpace_le le_rfl
  have hR := contRecord_measurable (cutObserved E.observed hσ)
  rw [← Measure.snd_compProd, ← cut_joint floor W hm P, Measure.snd,
    Measure.map_map measurable_snd (hZm.prodMk hR)]
  rfl

/-- Every conditional chance of the continuation given everything at the cut
is the continuation kernel's chance at the actual complete retained state. -/
theorem cut_conditional {S : Set (ContRecord A N n V Λ)} (hS : MeasurableSet S) :
    μ[(contRecord (cutObserved E.observed hσ) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
        hσ.measurableSpace] =ᵐ[μ]
      fun ω ↦ (continuation law P (prepared W ω)).real S := by
  have hG := hσ.measurableSpace_le
  have hZ := prepared_known W
  have hZm : Measurable (prepared W) := hZ.mono hG le_rfl
  have hR := contRecord_measurable (cutObserved E.observed hσ)
  have hRS : MeasurableSet (contRecord (cutObserved E.observed hσ) ⁻¹' S) := hR hS
  have hk : Measurable fun z ↦ continuation law P z S := Kernel.measurable_coe _ hS
  have hg : Measurable[hσ.measurableSpace] fun ω ↦ (continuation law P (prepared W ω)).real S :=
    (hk.comp hZ).ennreal_toReal
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG
    ((integrable_const (1 : ℝ)).indicator hRS) (fun s _ _ ↦ ?_) (fun F hF _ ↦ ?_)
    hg.aestronglyMeasurable).symm
  · exact (Integrable.of_bound (hg.mono hG le_rfl).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)).integrableOn
  · have he := cut_edge floor W hm P F hF
    have hl := congrArg (fun ρ : Measure ((MindsEntering A N n V Λ × Zw) × ContRecord A N n V Λ) ↦
      ρ (univ ×ˢ S)) he
    rw [Measure.map_apply (hZm.prodMk hR) (MeasurableSet.univ.prod hS),
      Measure.compProd_apply_prod MeasurableSet.univ hS, Measure.restrict_univ,
      lintegral_map hk hZm, Measure.restrict_apply (hZm.prodMk hR (MeasurableSet.univ.prod hS))]
      at hl
    have hpre : (fun ω ↦ (prepared W ω, contRecord (cutObserved E.observed hσ) ω)) ⁻¹'
        (univ ×ˢ S) = contRecord (cutObserved E.observed hσ) ⁻¹' S := by
      ext ω; simp
    rw [hpre] at hl
    rw [integral_indicator hRS, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply' (hG _ hF), hl]
    exact integral_toReal (f := fun ω ↦ continuation law P (prepared W ω) S)
      (hk.comp hZm).aemeasurable (Filter.Eventually.of_forall fun ω ↦ measure_lt_top _ _)

/-- The unconditional chance is the mixture of the continuation kernel's
chances over the actual law of the complete retained state. -/
theorem cut_mixture {S : Set (ContRecord A N n V Λ)} (hS : MeasurableSet S) :
    μ.real (contRecord (cutObserved E.observed hσ) ⁻¹' S) =
      ∫ z, (continuation law P z).real S ∂(μ.map (prepared W)) := by
  have hZm : Measurable (prepared W) := (prepared_known W).mono hσ.measurableSpace_le le_rfl
  have hR := contRecord_measurable (cutObserved E.observed hσ)
  rw [← map_measureReal_apply hR hS, cut_record_law floor W hm P, Measure.real,
    Measure.bind_apply hS (Kernel.aemeasurable _), ← integral_toReal
      (Kernel.measurable_coe _ hS).aemeasurable (Filter.Eventually.of_forall fun z ↦
        measure_lt_top _ _)]
  rfl

/-- A fixed complete retained state reduces the chance to the continuation
kernel's chance at that state. -/
theorem cut_fixed {S : Set (ContRecord A N n V Λ)} (hS : MeasurableSet S)
    (z : MindsEntering A N n V Λ × Zw) (hz : ∀ᵐ ω ∂μ, prepared W ω = z) :
    μ.real (contRecord (cutObserved E.observed hσ) ⁻¹' S) = (continuation law P z).real S := by
  have hZm : Measurable (prepared W) := (prepared_known W).mono hσ.measurableSpace_le le_rfl
  rw [cut_mixture floor W hm P hS, Measure.map_congr hz, Measure.map_const, measure_univ,
    one_smul]
  exact integral_dirac' (fun z ↦ (continuation law P z).real S) z
    (Kernel.measurable_coe _ hS).ennreal_toReal.stronglyMeasurable

end Consequences
end
end MindFormal.A769RestartConsumers
