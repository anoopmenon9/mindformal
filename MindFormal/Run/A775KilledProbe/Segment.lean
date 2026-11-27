import MindFormal.Run.A769RestartConsumers.Reads
import MindFormal.Run.A764RetentionMonotone.NativeOrbit
import MindFormal.Tools.A775KilledProbe.Products

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! One segment of an exogenous history: the complete-history restart at a fixed boundary, read
jointly with the complete information at the segment's end.

The history's world is an exogenous program `u`: at every calendar time it emits `u t` to every
mind whatever the acts and the sample (`Exogenous`). After a boundary `c` the world is that program
read from `c` on (`afterRespond`), a cut world in L769's sense with nothing retained and no data
(`cutWorld`). The restart's measurably pathwise well-posed coupling for that world, read over the
segment's duration `ℓ` (L759's `WellPosed`, its fixed-duration instrument L764's), is kept as the
hypothesis it is there.

Proved: the segment kernel `segment P` (fresh innovations with the standard Wiener law of the
finite source set, then the coupling's response; `segment_apply`) is the conditional law, given
everything at `c`, of the complete continuation record after `c` together with the complete
information at `c + ℓ`, read at the actual complete information at `c` (`segment_edge`). Hence the
law step (`segment_step`) and every bounded read on every event known at `c`
(`segment_setIntegral`). Complete information is every mind's state, both remaining releases and
the live pulses (L764's `infoAt`); nothing about the past enters except through it. -/

namespace MindFormal.A775KilledProbe
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
  A769RestartConsumers A764RetentionMonotone
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Complete information at a boundary: every mind's state, both remaining releases and the live
attention pulses; an exogenous world retains nothing more. -/
abbrev Info (A : Type*) (N n : A → ℕ) (V Λ : A → Type*) := MindsEntering A N n V Λ × Unit

/-- The complete information of a run at calendar time `t`. -/
def info (r : ObservedContinuation μ ℱ A N n V Λ J) (t : ℝ≥0) (ω : Ω) : Info A N n V Λ :=
  (infoAt r t ω, ())

/-- An exogenous program: the input to every mind at every calendar time. -/
abbrev Program (A : Type*) (N : A → ℕ) := ℝ≥0 → GroupInput A N

/-- The experiment's world is the exogenous program `u`. -/
def Exogenous (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (u : Program A N) : Prop :=
  ∀ t h ω, E.receipts.emit t h ω = u t

/-- The world after a boundary `c`: the program read from calendar time `c` on. -/
def afterRespond (u : Program A N) (c : ℝ≥0) : WorldResponse A N n V Λ Unit Unit :=
  fun t _ _ _ ↦ u (c + t)

omit [Fintype J] [IsProbabilityMeasure μ] in
theorem info_measurable (r : ObservedContinuation μ ℱ A N n V Λ J) (t : ℝ≥0) :
    Measurable (info r t) :=
  (infoAt_measurable r t).prodMk measurable_const

omit [Fintype J] [IsProbabilityMeasure μ] in
/-- The complete information at `t` is known at `t`. -/
theorem info_known (r : ObservedContinuation μ ℱ A N n V Λ J) (t : ℝ≥0) :
    Measurable[ℱ t] (info r t) := by
  have h := entering_measurable (cutObserved r (const_stopping (ℱ := ℱ) t))
  rw [cutFiltration_zero, IsStoppingTime.measurableSpace_const] at h
  have he : entering (cutObserved r (const_stopping (ℱ := ℱ) t)) = infoAt r t :=
    funext fun ω ↦ entering_cut r _ ω
  rw [he] at h
  exact h.prodMk measurable_const

omit [Fintype J] [IsProbabilityMeasure μ] in
/-- The continuation cut at `σ` and read at elapsed `Δ` carries the original run's complete
information at `σ + Δ`. -/
theorem endEntering_cut (r : ObservedContinuation μ ℱ A N n V Λ J) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0))) (Δ : Ω → ℝ≥0) (ω : Ω) :
    endEntering (cutObserved r hσ) Δ ω = infoAt r (σ ω + Δ ω) ω := by
  simp only [endEntering, infoAt]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only
  · funext a c
    rw [cut_release_compose]
    exact cutRelease_congr r rfl a c
  · funext a
    rw [cut_pulse_compose]
    exact cutPulse_congr r rfl a

variable (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
/-- The exogenous world after a fixed boundary, as a cut world with nothing retained and no data. -/
def cutWorld {u : Program A N} (hu : Exogenous E u) (c : ℝ≥0) :
    CutWorld hB E (const_stopping (ℱ := ℱ) c) (afterRespond (n := n) (V := V) (Λ := Λ) u c)
      (Kernel.const _ (Measure.dirac ())) where
  state _ := ()
  state_known := measurable_const
  data _ := ()
  data_measurable := measurable_const
  actual _ _ _ := hu _ _ _
  conditional := unit_edgeLaw _
    ((((entering_measurable _).mono ((cutFiltration _).le 0) le_rfl).prodMk
      measurable_const).aemeasurable.prodMk (hB.aemeasurable_futureAt (const_stopping c)))

variable {E}

/-- The segment response: from complete information, innovations and (no) world data, the
complete continuation record and the complete information at the segment's end. -/
def segmentResponse {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {u : Program A N} {c ℓ : ℝ≥0}
    (P : WellPosed hB memb (afterRespond (n := n) (V := V) (Λ := Λ) u c)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (p : Info A N n V Λ × (Sources J × Unit)) : ContRecord A N n V Λ × Info A N n V Λ :=
  ((P.response p).1, ((P.response p).2, ()))

omit [Fintype J] in
theorem segmentResponse_measurable {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {u : Program A N} {c ℓ : ℝ≥0}
    (P : WellPosed hB memb (afterRespond (n := n) (V := V) (Λ := Λ) u c)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ)) :
    Measurable (segmentResponse P) :=
  P.measurable.fst.prodMk (P.measurable.snd.prodMk measurable_const)

/-- **The complete segment kernel.** Fresh innovations with the standard Wiener law of the
finite source set, then the coupling's response: from complete information at a boundary, the law
of the complete continuation record and of the complete information at the segment's end. -/
def segment {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {u : Program A N} {c ℓ : ℝ≥0}
    (P : WellPosed hB memb (afterRespond (n := n) (V := V) (Λ := Λ) u c)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ)) :
    Kernel (Info A N n V Λ) (ContRecord A N n V Λ × Info A N n V Λ) :=
  freshKernel (Kernel.const _ (Measure.dirac ())) (segmentResponse P)

instance segment_markov {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {u : Program A N} {c ℓ : ℝ≥0}
    (P : WellPosed hB memb (afterRespond (n := n) (V := V) (Λ := Λ) u c)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ)) :
    IsMarkovKernel (segment P) :=
  respond_markov _ (segmentResponse_measurable P)

/-- The segment kernel is defined analytically: its chance of a set of outcomes is the standard
Wiener probability of the innovation paths whose response lands in that set. -/
theorem segment_apply {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {u : Program A N} {c ℓ : ℝ≥0}
    (P : WellPosed hB memb (afterRespond (n := n) (V := V) (Λ := Λ) u c)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (z : Info A N n V Λ) {S : Set (ContRecord A N n V Λ × Info A N n V Λ)}
    (hS : MeasurableSet S) :
    segment P z S = freshSources J {w | segmentResponse P (z, (w, ())) ∈ S} := by
  have hF := segmentResponse_measurable P
  have hz : Measurable fun y : Sources J × Unit ↦ segmentResponse P (z, y) :=
    hF.comp measurable_prodMk_left
  rw [segment, freshKernel, respond_apply _ hF, Measure.map_apply hz hS,
    Kernel.compProd_apply (hz hS), Kernel.const_apply]
  simp only [Kernel.const_apply]
  have he : ∀ w : Sources J, (Measure.dirac ()) (Prod.mk w ⁻¹'
      ((fun y : Sources J × Unit ↦ segmentResponse P (z, y)) ⁻¹' S)) =
      {w : Sources J | segmentResponse P (z, (w, ())) ∈ S}.indicator 1 w := by
    intro w
    rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    simp only [Set.indicator, mem_preimage, Pi.one_apply]
    rfl
  simp_rw [he]
  exact lintegral_indicator_one (hz.comp (measurable_id.prodMk measurable_const) hS)

/-- The actual continuation after the boundary `c` of an experiment whose world is the exogenous
program `u`. -/
abbrev cutAt (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (c : ℝ≥0) : ObservedContinuation μ (cutFiltration (const_stopping (ℱ := ℱ) (Ω := Ω) c))
      A N n V Λ J :=
  cutObserved E.observed (const_stopping c)

/-- **The restart at one fixed boundary, with the segment's end.** Given everything at the
boundary `c`, the complete continuation record after `c` and the complete information at `c + ℓ`
have the segment kernel read at the actual complete information at `c`. -/
theorem segment_edge (floor : A674GeneralNoise.FloorOnly E) {u : Program A N}
    (hu : Exogenous E u) (c ℓ : ℝ≥0)
    (P : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u c)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ)) :
    EdgeLaw (ℱ c) μ (info E.observed c)
      (fun ω ↦ (contRecord (cutAt E c) ω, info E.observed (c + ℓ) ω)) (segment P) := by
  have hσ := const_stopping (ℱ := ℱ) (Ω := Ω) c
  let W := cutWorld E hu c
  have hG := hσ.measurableSpace_le
  have hZ := prepared_known W
  have hZm : Measurable (prepared W) := hZ.mono hG le_rfl
  have hfa := hB.aemeasurable_futureAt hσ
  set β := hfa.mk _ with hβdef
  have hβ : Measurable β := hfa.measurable_mk
  have hβe : BrownianFiltration.futureAt B (fun _ ↦ c) =ᵐ[μ] β := hfa.ae_eq_mk
  have hind := indep_comap_congr_ae hβe (hB.futureAt_indep hσ)
  have hlawβ : μ.map β = freshSources J := by
    rw [← Measure.map_congr hβe, hB.map_futureAt_eq_paths hσ]
    exact paths_law hB
  have h1 : EdgeLaw hσ.measurableSpace μ (prepared W) β
      (Kernel.const _ (freshSources J)) := by
    rw [← hlawβ]
    exact EdgeLaw.of_indep hG hZ hβ hind
  have h2 : EdgeLaw hσ.measurableSpace μ (fun ω ↦ (prepared W ω, β ω)) W.data
      (Kernel.const _ (Measure.dirac ())) :=
    W.conditional.congr_ae_left (by
      filter_upwards [hβe] with ω hω
      simp only [prepared, hω])
  have h3 := h1.compose hZm hβ W.data_measurable h2
  have h4 := h3.respond hZm (hβ.prodMk W.data_measurable) (segmentResponse_measurable P)
  have hnat : CutNative hB E.observed.member hσ (cutObserved E.observed hσ)
      (fun t h ω ↦ afterRespond (n := n) (V := V) (Λ := Λ) u c t (prepared W ω) (W.data ω) h) := by
    have h := actual_cutNative hB E floor hσ
    have he : cutEmit E.observed E.receipts (fun _ ↦ c) =
        fun t h ω ↦ afterRespond (n := n) (V := V) (Λ := Λ) u c t (prepared W ω) (W.data ω) h := by
      funext t h ω
      exact W.actual t h ω
    rw [he] at h
    exact h
  have hwp := P.unique (fun _ ↦ c) hσ (cutObserved E.observed hσ) (prepared W) W.data hZ
    W.data_measurable (fun _ ↦ rfl) hnat
  have hprep : prepared W = info E.observed c := funext fun ω ↦ by
    simp only [prepared, info]
    rw [entering_cut]
  have h5 := h4.congr_ae (Y' := fun ω ↦ (contRecord (cutAt E c) ω, info E.observed (c + ℓ) ω)) (by
    filter_upwards [hwp, hβe] with ω hw hb
    simp only [segmentResponse]
    rw [← hb, ← hw]
    simp only [delayInstrument, info]
    rw [endEntering_cut])
  rw [hprep, IsStoppingTime.measurableSpace_const] at h5
  exact h5

variable (floor : A674GeneralNoise.FloorOnly E) {u : Program A N} (hu : Exogenous E u)
  (c ℓ : ℝ≥0)
  (P : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u c)
    (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
include floor hu

omit [Fintype J] floor hu in
theorem contRecord_cutAt_measurable : Measurable (contRecord (cutAt E c)) :=
  contRecord_measurable _

/-- The law of the complete information at the segment's end is the state marginal of the
segment kernel applied to its law at the boundary. -/
theorem segment_step :
    μ.map (info E.observed (c + ℓ)) = stateKernel (segment P) ∘ₘ μ.map (info E.observed c) := by
  have hj := (segment_edge floor hu c ℓ P).joint
  have hz := info_measurable E.observed c
  have hm : Measurable fun ω ↦ (info E.observed c ω,
      (contRecord (cutAt E c) ω, info E.observed (c + ℓ) ω)) :=
    hz.prodMk ((contRecord_cutAt_measurable (E := E) c).prodMk (info_measurable _ _))
  rw [stateKernel, ← Measure.map_comp _ _ measurable_snd, ← Measure.snd_compProd, ← hj,
    Measure.snd, Measure.map_map measurable_snd hm,
    Measure.map_map measurable_snd (measurable_snd.comp hm)]
  rfl

/-- Every bounded read of the complete continuation record and the end information, on every
event known at the boundary, is the segment kernel's average at the actual complete information
at the boundary, integrated over that event. -/
theorem segment_setIntegral {F : Set Ω} (hF : MeasurableSet[ℱ c] F)
    {g : Info A N n V Λ × (ContRecord A N n V Λ × Info A N n V Λ) → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ p, |g p| ≤ C) :
    ∫ ω in F, g (info E.observed c ω, (contRecord (cutAt E c) ω, info E.observed (c + ℓ) ω)) ∂μ =
      ∫ ω in F, (∫ y, g (info E.observed c ω, y) ∂(segment P (info E.observed c ω))) ∂μ :=
  edgeLaw_setIntegral (segment_edge floor hu c ℓ P) (info_measurable _ _)
    ((contRecord_cutAt_measurable (E := E) c).prodMk (info_measurable _ _)) hF hg hC

end
end MindFormal.A775KilledProbe
