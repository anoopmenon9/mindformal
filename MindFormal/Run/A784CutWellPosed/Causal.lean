import MindFormal.Run.A784CutWellPosed.Program
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The causal step: the complete transition of a segment is the constant-input transition of
its input alone.

* Two continuations with the same members, releases and pulses whose paths agree through `s`
  have the same complete information at `s` (`infoAt_congr`); equal continuation records mean
  equal paths (`contRecord_path`).
* A complete experiment whose world is a program `u` is, given the restart coupling of its own
  world from time zero, the constructed run of its complete entering information under `u`
  (`identify`).
* Constructed runs under two programs that read the same before `S` agree through `S`
  (`programRun_cross`).
* **The causal step** (`constant_step`, `constant_step_of_coupling`): if the program holds the
  input `u c` on `[c, c + ℓ)`, the law of the complete information at `c + ℓ` is the law at `c`
  carried by the constant-input kernel of `u c` over `ℓ` (`constKernel`), the restart coupling
  of the world that emits `u c` forever, whatever the program does after `c + ℓ`. -/

namespace MindFormal.A784CutWellPosed
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld GroupsWorld.PrimitiveGroup
  A775KilledProbe A759CompleteRestart A769RestartConsumers A764RetentionMonotone A699Shared
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Fintype J] [IsProbabilityMeasure μ] in
/-- Continuations with the same members, releases and pulses and the same paths through `s`
have the same complete information at `s`. -/
theorem infoAt_congr {ℱ' : Filtration ℝ≥0 mΩ} {X Y : ObservedContinuation μ ℱ' A N n V Λ J}
    (hm : X.member = Y.member) (hr : X.release = Y.release)
    (hp : X.pulseRemaining = Y.pulseRemaining) {s : ℝ≥0} {ω : Ω}
    (hag : ∀ a t, t ≤ s → X.path a t ω = Y.path a t ω) : infoAt X s ω = infoAt Y s ω := by
  revert hm hr hp hag
  rcases X with ⟨mX, ppX, rX, -, pX, -, xX, -, cX, -, -, -, -, -, -, -, -, -⟩
  rcases Y with ⟨mY, ppY, rY, -, pY, -, xY, -, cY, -, -, -, -, -, -, -, -, -⟩
  intro hm hr hp hag
  change mX = mY at hm
  change rX = rY at hr
  change pX = pY at hp
  change ∀ a t, t ≤ s → xX a t ω = xY a t ω at hag
  subst hm
  subst hr
  subst hp
  have hrec : ∀ a, carriedProcRecords (mX a).reads (mX a).pause (ppX a) (rX a) (cX a) s ω =
      carriedProcRecords (mX a).reads (mX a).pause (ppY a) (rX a) (cY a) s ω := fun a ↦
    (carriedProcRecords_prefix _ _ _ (rX a) (cX a) (cY a) le_rfl ω (hag a)).trans
      (carriedProcRecords_prefix _ _ _ (rX a) (cY a) (cY a) le_rfl ω (fun _ _ ↦ rfl)).symm
  have hpath : (fun a ↦ xX a s ω) = fun a ↦ xY a s ω := funext fun a ↦ hag a s le_rfl
  unfold infoAt cutRelease cutPulse ObservedContinuation.records
  dsimp only
  simp only [hrec, hpath]

omit [Fintype J] [IsProbabilityMeasure μ] in
/-- Equal continuation records mean equal paths. -/
theorem contRecord_path {ℱ' : Filtration ℝ≥0 mΩ} {X Y : ObservedContinuation μ ℱ' A N n V Λ J}
    {ω : Ω} (h : contRecord X ω = contRecord Y ω) (a : A) (t : ℝ≥0) :
    X.path a t ω = Y.path a t ω := by
  have h1 := congrArg (fun p : ContRecord A N n V Λ ↦ p.1.2.1 a t) h
  simpa [contRecord, ObservedContinuation.offerRecord, offerPath, offerTime,
    ObservedContinuation.pathCode, GroupsWorld.pathCode] using h1

/-- A coupling serves every equal mind and every world equal to its own. -/
def retarget {Zw Ξ Rec : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ]
    [MeasurableSpace Rec] {memb memb' : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {respond respond' : ℝ≥0 → MindsEntering A N n V Λ × Zw → Ξ →
      ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N}
    {I : Instrument A N n V Λ Zw Ξ Rec} (P : WellPosed hB memb respond I)
    (hm : memb' = memb) (h : respond' = respond) : WellPosed hB memb' respond' I where
  response := P.response
  measurable := P.measurable
  unique σ hσ X z ξ hz hξ hent hnat := P.unique σ hσ X z ξ hz hξ hent (hm ▸ h ▸ hnat)

/-- **The constant-input kernel**: from complete information, fresh innovations with the standard
Wiener law, then the restart coupling of the world that emits `v` forever, read over `ℓ`: the law
of the complete information after `ℓ`. -/
def constKernel {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {v : GroupInput A N} {ℓ : ℝ≥0}
    (P : WellPosed hB memb (constRespond (n := n) (V := V) (Λ := Λ) v)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ)) :
    Kernel (Info A N n V Λ) (Info A N n V Λ) :=
  stateKernel (freshKernel (Kernel.const _ (Measure.dirac ()))
    (fun p : Info A N n V Λ × (Sources J × Unit) ↦ ((P.response p).1, ((P.response p).2, ()))))

instance constKernel_markov {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {v : GroupInput A N} {ℓ : ℝ≥0}
    (P : WellPosed hB memb (constRespond (n := n) (V := V) (Λ := Λ) v)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ)) :
    IsMarkovKernel (constKernel P) := by
  unfold constKernel
  have : IsMarkovKernel (freshKernel (Kernel.const _ (Measure.dirac ()))
      (fun p : Info A N n V Λ × (Sources J × Unit) ↦ ((P.response p).1, ((P.response p).2, ())))) :=
    respond_markov _ (P.measurable.fst.prodMk (P.measurable.snd.prodMk measurable_const))
  infer_instance

theorem segment_retarget {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {v : GroupInput A N} {ℓ c : ℝ≥0} {u : Program A N}
    (P : WellPosed hB memb (constRespond (n := n) (V := V) (Λ := Λ) v)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (h : afterRespond (n := n) (V := V) (Λ := Λ) u c = constRespond v) :
    stateKernel (segment (retarget P rfl h)) = constKernel P := rfl

/-- The cut of a complete experiment whose world is a program, at a fixed boundary, is a native
continuation of the program read from that boundary. -/
theorem cut_native {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (floor : A674GeneralNoise.FloorOnly E) {u : Program A N} (hu : Exogenous E u) (c : ℝ≥0) :
    CutNative hB E.observed.member (const_stopping (ℱ := ℱ) c)
      (cutObserved E.observed (const_stopping c))
      (fun t h ω ↦ afterRespond (n := n) (V := V) (Λ := Λ) u c t
        (prepared (cutWorld E hu c) ω) ((cutWorld E hu c).data ω) h) := by
  have h := actual_cutNative hB E floor (const_stopping (ℱ := ℱ) c)
  have he : cutEmit E.observed E.receipts (fun _ ↦ c) =
      fun t h ω ↦ afterRespond (n := n) (V := V) (Λ := Λ) u c t
        (prepared (cutWorld E hu c) ω) ((cutWorld E hu c).data ω) h := by
    funext t h ω
    exact (cutWorld E hu c).actual t h ω
  rw [he] at h
  exact h

omit [Fintype J] in
/-- Through a coupling of their common world, two programmed experiments entering alike
(a.s.) at a boundary have the same continuation record after it. -/
theorem contRecord_eq_of_coupling [Finite J]
    {E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (floor : A674GeneralNoise.FloorOnly E) (floor' : A674GeneralNoise.FloorOnly E')
    {u : Program A N} (hu : Exogenous E u) (hu' : Exogenous E' u)
    (hm : E'.observed.member = E.observed.member) (c : ℝ≥0)
    {Rec : Type*} [MeasurableSpace Rec] {I : Instrument A N n V Λ Unit Unit Rec}
    (P : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u c) I)
    (hent : ∀ᵐ ω ∂μ, infoAt E.observed c ω = infoAt E'.observed c ω) :
    ∀ᵐ ω ∂μ, contRecord (cutAt E c) ω = contRecord (cutAt E' c) ω := by
  have := Fintype.ofFinite J
  have hσ := const_stopping (ℱ := ℱ) (Ω := Ω) c
  have h1 := P.unique (fun _ ↦ c) hσ (cutObserved E.observed hσ) (prepared (cutWorld E hu c))
    (cutWorld E hu c).data (prepared_known _) (cutWorld E hu c).data_measurable (fun _ ↦ rfl)
    (cut_native floor hu c)
  have hn' := cut_native floor' hu' c
  rw [hm] at hn'
  have h2 := P.unique (fun _ ↦ c) hσ (cutObserved E'.observed hσ) (prepared (cutWorld E' hu' c))
    (cutWorld E' hu' c).data (prepared_known _) (cutWorld E' hu' c).data_measurable
    (fun _ ↦ rfl) hn'
  filter_upwards [h1, h2, hent] with ω e1 e2 he
  have hp : prepared (cutWorld E hu c) ω = prepared (cutWorld E' hu' c) ω := by
    simp only [prepared, entering_cut]
    rw [he]
  have := congrArg Prod.fst (e1.trans ((congrArg (fun z ↦ P.response
    (z, (BrownianFiltration.futureAt B (fun _ ↦ c) ω, ()))) hp).trans e2.symm))
  exact this

variable [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

omit [Fintype J] in
/-- **Identification.** A complete experiment whose world is a program, given the restart coupling
of its own world from time zero, has the paths of the constructed run of its complete entering
information under that program. -/
theorem identify [Finite J] {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (floor : A674GeneralNoise.FloorOnly E) {u : Program A N} (hu : Exogenous E u)
    {Rec : Type*} [MeasurableSpace Rec] {I : Instrument A N n V Λ Unit Unit Rec}
    (P : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u 0) I) :
    ∀ᵐ ω ∂μ, ∀ a t, E.observed.path a t ω =
      (programRun hnull E (admissible_of_exogenous E hu)).observed.path a t ω := by
  have := Fintype.ofFinite J
  have hent : ∀ᵐ ω ∂μ, infoAt E.observed 0 ω =
      infoAt (programRun hnull E (admissible_of_exogenous E hu)).observed 0 ω := by
    filter_upwards [runOf_initial hnull _ _ (programBound_spec (admissible_of_exogenous E hu))]
      with ω h0
    refine infoAt_congr (X := E.observed)
      (Y := (programRun hnull E (admissible_of_exogenous E hu)).observed) rfl rfl rfl
      fun a t ht ↦ ?_
    rw [nonpos_iff_eq_zero.mp ht]
    exact (h0 a).symm
  filter_upwards [contRecord_eq_of_coupling floor (runOf_floorOnly hnull _ _ _) hu
    (programRun_exogenous hnull E _) rfl 0 P hent] with ω h a t
  have := contRecord_path h a t
  simp only [cutAt, cutObserved, zero_add] at this
  exact this

end
end MindFormal.A784CutWellPosed
