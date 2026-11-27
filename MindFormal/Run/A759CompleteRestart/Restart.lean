import MindFormal.Run.A759CompleteRestart.CutNative
import MindFormal.Run.A759CompleteRestart.Compose
import MindFormal.Tools.A759CompleteRestart.Chain

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The complete-history restart of a native run at its encounter cuts.

Takes (all printed hypotheses of OM1 and GN6, kept as hypotheses):
* a complete native experiment `E` on its original finite Brownian ground,
  with the equations' activity-only zero floor;
* its declared encounter instrument `I`: a measurable completion/deadline
  duration and a measurable record read of the complete continuation,
  with the actual cuts `τ j` its successive stops, known by their stopping
  times;
* a time-homogeneous predictive world and return specification `W` at the
  retained state: at every cut the translated world program is one
  response `W.respond` of the complete retained state and of the world's
  data after the cut; the conditional law of those data given everything at
  the cut and the future innovations is one kernel `W.law`; the retained
  world state (pending requests, history, calendar phase) is known at the
  cut and moves by the world's own update;
* the measurably pathwise well-posed causal coupling `P`: one measurable
  response of the complete retained state, the future innovations and the
  world's data gives the continuation of every native continuation started
  at any finite stopping time (`CutNative`) with that world.

Provides (proved, not postulated):
* the actual complete retained state `Z j` (every mind's state, both
  remaining releases, live pulses, and the world's retained state), known
  at its cut; the continuation after the cut is a native continuation from
  that cut (`actual_cutNative`); the outgoing minds part is the cut
  continuation's state at the encounter's end (`Compose`);
* one computed kernel `kernel` from the complete retained state to the
  record and the next complete retained state: the future innovations have
  the original Wiener law independently of the past (strong Markov at the
  cut), the world's data then have `W.law`, and the response is `P`'s;
* `restart_chain`: at every encounter the conditional law of the record and
  the next state given everything at the cut is that same kernel read at
  the actual entering state (`Chain`), whence all pairwise laws, the
  entering-law recursion and every finite window law.

Instantiation: a consumer supplies its experiment, instrument, world
specification and well-posedness data, and uses `restart_chain`. Fresh
continuation means a conditional copy of the same joint continuation:
the world's data keep their dependence on the innovations and on the past
through the retained state. No finite memory, no Markov reduction to
(W,x,v,r), no independent future world and no stationary law is assumed. -/

namespace MindFormal.A759CompleteRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The minds' entering data at a cut: every state, both remaining releases
and the live attention pulses. -/
abbrev MindsEntering (A : Type*) (N n : A → ℕ) (V Λ : A → Type*) :=
  ((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) ×
    (((a : A) → Bool → ℝ≥0) × ((a : A) → Fin (N a) → ℝ≥0))

/-- The complete continuation record after a cut: the whole path, the push
increments, the received stream and both clock records, onset marks kept. -/
abbrev ContRecord (A : Type*) (N n : A → ℕ) (V Λ : A → Type*) :=
  OfferRecord A N n V Λ Unit

/-- The future innovations after a cut, as one family of paths. -/
abbrev Sources (J : Type*) := J → ℝ≥0 → ℝ

section Reads
variable {ℱ' : Filtration ℝ≥0 mΩ} (X : ObservedContinuation μ ℱ' A N n V Λ J)

def entering (ω : Ω) : MindsEntering A N n V Λ :=
  ((fun a ↦ X.path a 0 ω), ((fun a ↦ X.release a ω), (fun a ↦ X.pulseRemaining a ω)))

omit [Countable J] [IsProbabilityMeasure μ] in
theorem entering_measurable : Measurable[ℱ' 0] (entering X) := by
  have h1 : ∀ a, Measurable[ℱ' 0] (fun ω ↦ X.path a 0 ω) := fun a ↦ (X.adapted a 0).measurable
  have h2 := X.release_measurable
  have h3 := X.pulse_measurable
  let _ : MeasurableSpace Ω := ℱ' 0
  exact (Measurable.of_eval h1).prodMk ((Measurable.of_eval h2).prodMk (Measurable.of_eval h3))

def contRecord (ω : Ω) : ContRecord A N n V Λ :=
  X.offerRecord (fun _ ↦ 0) (fun _ ↦ ⊤) (fun _ ↦ ()) true true ω

omit [Countable J] [IsProbabilityMeasure μ] in
theorem contRecord_measurable : Measurable (contRecord X) :=
  X.measurable_offerRecord measurable_const measurable_const measurable_const _ _

/-- The minds' entering data at elapsed time `Δ`. -/
def endEntering (Δ : Ω → ℝ≥0) (ω : Ω) : MindsEntering A N n V Λ :=
  ((fun a ↦ X.path a (Δ ω) ω),
    ((fun a c ↦ cutRelease X Δ a ω c), (fun a ↦ cutPulse X Δ a ω)))

end Reads

/-- The declared encounter instrument: a completion/deadline duration and a
record read, both measurable functions of the complete continuation. -/
structure Instrument (A : Type*) [Fintype A] (N n : A → ℕ) (V Λ : A → Type*)
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] (Zw Ξ Rec : Type*)
    [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec] where
  duration : ContRecord A N n V Λ → ℝ≥0
  duration_measurable : Measurable duration
  record : (MindsEntering A N n V Λ × Zw) × (ContRecord A N n V Λ × Ξ) → Rec
  record_measurable : Measurable record

variable (hB : BrownianFiltration μ ℱ B)
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (τ : ℕ → Ω → ℝ≥0) (hτ : ∀ j, IsStoppingTime ℱ (fun ω ↦ (τ j ω : WithTop ℝ≥0)))
  {Zw Ξ Rec : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec]

/-- The actual continuation after cut `j`. -/
abbrev cut (j : ℕ) := cutObserved E.observed (hτ j)

/-- A time-homogeneous predictive world and return specification at the
retained state, at the actual cuts. -/
structure HomogeneousWorld (Zw Ξ : Type*) [MeasurableSpace Zw] [MeasurableSpace Ξ] where
  state : ℕ → Ω → Zw
  state_known : ∀ j, Measurable[(hτ j).measurableSpace] (state j)
  data : ℕ → Ω → Ξ
  data_measurable : ∀ j, Measurable (data j)
  respond : ℝ≥0 → MindsEntering A N n V Λ × Zw → Ξ →
    ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N
  actual : ∀ j t h ω, cutEmit E.observed E.receipts (τ j) t h ω =
    respond t (entering (cut hB E τ hτ j) ω, state j ω) (data j ω) h
  law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ
  law_markov : IsMarkovKernel law
  conditional : ∀ j, EdgeLaw (hτ j).measurableSpace μ
    (fun ω ↦ ((entering (cut hB E τ hτ j) ω, state j ω), BrownianFiltration.futureAt B (τ j) ω))
    (data j) law
  update : (MindsEntering A N n V Λ × Zw) × (ContRecord A N n V Λ × Ξ) → Zw
  update_measurable : Measurable update
  next : ∀ j, ∀ᵐ ω ∂μ, state (j + 1) ω =
    update ((entering (cut hB E τ hτ j) ω, state j ω), (contRecord (cut hB E τ hτ j) ω, data j ω))

/-- The measurably pathwise well-posed causal coupling: one measurable
response gives the complete continuation and the outgoing minds' data of
every native continuation started at any finite stopping time, from its
retained state, its future innovations and the world's data. -/
structure WellPosed (memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J)
    (respond : ℝ≥0 → MindsEntering A N n V Λ × Zw → Ξ →
      ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N)
    (I : Instrument A N n V Λ Zw Ξ Rec) where
  response : (MindsEntering A N n V Λ × Zw) × (Sources J × Ξ) →
    ContRecord A N n V Λ × MindsEntering A N n V Λ
  measurable : Measurable response
  unique : ∀ (σ : Ω → ℝ≥0) (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (X : ObservedContinuation μ (cutFiltration hσ) A N n V Λ J)
    (z : Ω → MindsEntering A N n V Λ × Zw) (ξ : Ω → Ξ),
    Measurable[hσ.measurableSpace] z → Measurable ξ → (∀ ω, (z ω).1 = entering X ω) →
    CutNative hB memb hσ X (fun t h ω ↦ respond t (z ω) (ξ ω) h) →
    ∀ᵐ ω ∂μ, (contRecord X ω, endEntering X (fun ω ↦ I.duration (contRecord X ω)) ω) =
      response (z ω, (BrownianFiltration.futureAt B σ ω, ξ ω))

variable {hB E τ hτ}

/-- The complete retained state at cut `j`. -/
def retained (W : HomogeneousWorld hB E τ hτ Zw Ξ) (j : ℕ) (ω : Ω) :
    MindsEntering A N n V Λ × Zw :=
  (entering (cut hB E τ hτ j) ω, W.state j ω)

/-- The actual record of encounter `j`, read by the declared instrument. -/
def record (W : HomogeneousWorld hB E τ hτ Zw Ξ) (I : Instrument A N n V Λ Zw Ξ Rec)
    (j : ℕ) (ω : Ω) : Rec :=
  I.record (retained W j ω, (contRecord (cut hB E τ hτ j) ω, W.data j ω))

/-- From a retained state, innovations and world data, the record and the
next complete retained state. -/
def outcome (W : HomogeneousWorld hB E τ hτ Zw Ξ) (I : Instrument A N n V Λ Zw Ξ Rec)
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    (P : WellPosed hB memb W.respond I)
    (p : (MindsEntering A N n V Λ × Zw) × (Sources J × Ξ)) :
    Rec × (MindsEntering A N n V Λ × Zw) :=
  (I.record (p.1, ((P.response p).1, p.2.2)),
    ((P.response p).2, W.update (p.1, ((P.response p).1, p.2.2))))

omit [Countable J] in
theorem outcome_measurable (W : HomogeneousWorld hB E τ hτ Zw Ξ)
    (I : Instrument A N n V Λ Zw Ξ Rec)
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    (P : WellPosed hB memb W.respond I) : Measurable (outcome W I P) := by
  have hr := P.measurable
  have hq : Measurable fun p : (MindsEntering A N n V Λ × Zw) × (Sources J × Ξ) ↦
      (p.1, ((P.response p).1, p.2.2)) :=
    measurable_fst.prodMk (hr.fst.prodMk measurable_snd.snd)
  exact (I.record_measurable.comp hq).prodMk (hr.snd.prodMk (W.update_measurable.comp hq))

/-- The original Wiener law of the whole source family. -/
def wiener (B : J → ℝ≥0 → Ω → ℝ) (μ : Measure Ω) : Measure (Sources J) :=
  μ.map (fun ω j t ↦ B j t ω)

/-- The computed complete encounter kernel: fresh innovations with the
original Wiener law, the world's data by the specified law given the
retained state and those innovations, then the native response. -/
def kernel (W : HomogeneousWorld hB E τ hτ Zw Ξ) (I : Instrument A N n V Λ Zw Ξ Rec)
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    (P : WellPosed hB memb W.respond I) :
    Kernel (MindsEntering A N n V Λ × Zw) (Rec × (MindsEntering A N n V Λ × Zw)) :=
  respond (Kernel.const _ (wiener B μ) ⊗ₖ W.law) (outcome W I P)

variable [Finite J]

omit [Countable J] [Finite J] in
instance wiener_probability : IsProbabilityMeasure (wiener B μ) := by
  unfold wiener
  infer_instance

omit [Countable J] [Finite J] in
instance kernel_markov (W : HomogeneousWorld hB E τ hτ Zw Ξ)
    (I : Instrument A N n V Λ Zw Ξ Rec)
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    (P : WellPosed hB memb W.respond I) : IsMarkovKernel (kernel W I P) := by
  have := W.law_markov
  exact respond_markov _ (outcome_measurable W I P)

omit [Countable J] [Finite J] in
theorem retained_known (W : HomogeneousWorld hB E τ hτ Zw Ξ) (j : ℕ) :
    Measurable[(hτ j).measurableSpace] (retained W j) := by
  have he := entering_measurable (cut hB E τ hτ j)
  rw [cutFiltration_zero] at he
  exact Measurable.prodMk he (W.state_known j)

omit [Countable J] [IsProbabilityMeasure μ] [Finite J] in
theorem cutRelease_congr (r : ObservedContinuation μ ℱ A N n V Λ J) {σ σ' : Ω → ℝ≥0}
    {ω : Ω} (h : σ ω = σ' ω) (a : A) (c : Bool) :
    cutRelease r σ a ω c = cutRelease r σ' a ω c := by
  simp only [cutRelease, h]

omit [Countable J] [IsProbabilityMeasure μ] [Finite J] in
theorem cutPulse_congr (r : ObservedContinuation μ ℱ A N n V Λ J) {σ σ' : Ω → ℝ≥0}
    {ω : Ω} (h : σ ω = σ' ω) (a : A) :
    cutPulse r σ a ω = cutPulse r σ' a ω := by
  simp only [cutPulse, h]

omit [Countable J] [Finite J] in
/-- The outgoing minds' retained data: the entering data at the next cut
are the cut continuation's state, remaining releases and live pulses at the
encounter's end. -/
theorem outgoing_minds (I : Instrument A N n V Λ Zw Ξ Rec)
    (stops : ∀ j ω, τ (j + 1) ω = τ j ω + I.duration (contRecord (cut hB E τ hτ j) ω))
    (j : ℕ) (ω : Ω) :
    entering (cut hB E τ hτ (j + 1)) ω =
      endEntering (cut hB E τ hτ j) (fun ω ↦ I.duration (contRecord (cut hB E τ hτ j) ω)) ω := by
  have hs := stops j ω
  simp only [entering, endEntering]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · funext a
    change E.observed.path a (τ (j + 1) ω + 0) ω = E.observed.path a (τ j ω + _) ω
    rw [add_zero, hs]
  · funext a c
    rw [cut_release_compose]
    exact cutRelease_congr _ hs a c
  · funext a
    rw [cut_pulse_compose]
    exact cutPulse_congr _ hs a

/-- The complete-history restart: at every encounter cut, the conditional
law of the record and the next complete retained state, given everything at
the cut, is the one computed kernel read at the actual retained state. -/
theorem restart_chain (floor : A674GeneralNoise.FloorOnly E)
    (W : HomogeneousWorld hB E τ hτ Zw Ξ) (I : Instrument A N n V Λ Zw Ξ Rec)
    (P : WellPosed hB E.observed.member W.respond I)
    (stops : ∀ j ω, τ (j + 1) ω = τ j ω + I.duration (contRecord (cut hB E τ hτ j) ω))
    (known : ∀ j, Measurable[(hτ (j + 1)).measurableSpace] (record W I j)) :
    Chain μ (fun j ↦ (hτ j).measurableSpace) (retained W) (record W I) (kernel W I P) := by
  have hmono : Monotone (fun j ↦ (hτ j).measurableSpace) := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    refine (hτ j).measurableSpace_mono (hτ (j + 1)) fun ω ↦ ?_
    exact WithTop.coe_le_coe.mpr (by rw [stops j ω]; exact le_self_add)
  refine ⟨fun j ↦ (hτ j).measurableSpace_le, hmono, retained_known W, known, fun j ↦ ?_⟩
  have hG := (hτ j).measurableSpace_le
  have hZ := retained_known W j
  have hZm : Measurable (retained W j) := hZ.mono hG le_rfl
  -- the future innovations, through a measurable version
  have hfa := hB.aemeasurable_futureAt (hτ j)
  set β := hfa.mk _ with hβdef
  have hβ : Measurable β := hfa.measurable_mk
  have hβe : BrownianFiltration.futureAt B (τ j) =ᵐ[μ] β := hfa.ae_eq_mk
  have hind := indep_comap_congr_ae hβe (hB.futureAt_indep (hτ j))
  have hlawβ : μ.map β = wiener B μ := by
    rw [← Measure.map_congr hβe, hB.map_futureAt_eq_paths (hτ j)]
    rfl
  have h1 : EdgeLaw (hτ j).measurableSpace μ (retained W j) β
      (Kernel.const _ (wiener B μ)) := by
    rw [← hlawβ]
    exact EdgeLaw.of_indep hG hZ hβ hind
  have h2 : EdgeLaw (hτ j).measurableSpace μ (fun ω ↦ (retained W j ω, β ω)) (W.data j) W.law :=
    (W.conditional j).congr_ae_left (by
      filter_upwards [hβe] with ω hω
      simp only [retained, hω])
  have := W.law_markov
  have h3 := h1.compose hZm hβ (W.data_measurable j) h2
  have h4 := h3.respond hZm (hβ.prodMk (W.data_measurable j)) (outcome_measurable W I P)
  refine h4.congr_ae ?_
  -- identification of the actual record and next state with the response
  have hnat : CutNative hB E.observed.member (hτ j) (cut hB E τ hτ j)
      (fun t h ω ↦ W.respond t (retained W j ω) (W.data j ω) h) := by
    have h := actual_cutNative hB E floor (hτ j)
    have he : cutEmit E.observed E.receipts (τ j) =
        fun t h ω ↦ W.respond t (retained W j ω) (W.data j ω) h := by
      funext t h ω
      exact W.actual j t h ω
    rw [he] at h
    exact h
  have hwp := P.unique (τ j) (hτ j) (cut hB E τ hτ j) (retained W j) (W.data j) hZ
    (W.data_measurable j) (fun _ ↦ rfl) hnat
  filter_upwards [hwp, hβe, W.next j] with ω hw hb hn
  rw [← hb]
  simp only [outcome]
  rw [← hw]
  simp only [record, retained]
  refine Prod.ext rfl (Prod.ext ?_ hn.symm)
  exact (outgoing_minds I stops j ω).symm

end
end MindFormal.A759CompleteRestart
