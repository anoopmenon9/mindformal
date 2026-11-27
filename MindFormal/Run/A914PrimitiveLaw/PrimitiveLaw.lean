import MindFormal.Run.A914PrimitiveLaw.Canonical
import MindFormal.Run.A914PrimitiveLaw.Unique
import MindFormal.Run.A914PrimitiveLaw.Transport
import MindFormal.Run.A897NativeProbability.LocalComplete
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 8

/-! The run's law as a function of its primitives. A complete experiment is
read through its primitives: the entering information, the presentation's
randomness and a continuous version of its source paths. On the canonical
ground of their law the constructed native run of the same members and
presentation is fixed by the law alone. Pulled back along the primitives and
read on the actual ground, it matches the experiment's own group, so by
pathwise uniqueness the experiment's path and both records are the canonical
run's, evaluated at the experiment's primitives, almost surely. -/

namespace MindFormal.A914PrimitiveLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld
open scoped NNReal ENNReal
open A759CompleteRestart (MindsEntering entering entering_measurable)

section Version
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- A measurable null set off which every source path is continuous. -/
def badSet (μ : Measure Ω) (B : J → ℝ≥0 → Ω → ℝ) : Set Ω :=
  toMeasurable μ {ω | ¬ ∀ j, Continuous fun t ↦ B j t ω}

theorem badSet_null (hB : BrownianFiltration μ ℱ B) : μ (badSet μ B) = 0 := by
  rw [badSet, measure_toMeasurable]
  exact ae_iff.mp (ae_all_iff.mpr fun j ↦ (hB.brownian j).cont)

open Classical in
/-- The continuous version of the sources. -/
def sourceVersion (μ : Measure Ω) (B : J → ℝ≥0 → Ω → ℝ) (j : J) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ badSet μ B then 0 else B j t ω

theorem sourceVersion_continuous (j : J) (ω : Ω) :
    Continuous fun t ↦ sourceVersion μ B j t ω := by
  classical
  by_cases h : ω ∈ badSet μ B
  · simp only [sourceVersion, h, ite_true]
    exact continuous_const
  · have h' : ω ∉ {ω | ¬ ∀ j, Continuous fun t ↦ B j t ω} :=
      fun h' ↦ h (subset_toMeasurable _ _ h')
    simp only [mem_ofPred_eq, not_not] at h'
    simpa only [sourceVersion, h, ite_false] using h' j

theorem sourceVersion_ae (hB : BrownianFiltration μ ℱ B) :
    ∀ᵐ ω ∂μ, ∀ j t, sourceVersion μ B j t ω = B j t ω := by
  have h : ∀ᵐ ω ∂μ, ω ∉ badSet μ B := measure_eq_zero_iff_ae_notMem.mp (badSet_null hB)
  filter_upwards [h] with ω h j t
  simp only [sourceVersion, h, ite_false]

theorem sourceVersion_brownian (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    BrownianFiltration μ ℱ (sourceVersion μ B) := by
  classical
  have hae := sourceVersion_ae hB
  have hmod : ∀ j t, sourceVersion μ B j t =ᵐ[μ] B j t := fun j t ↦ hae.mono fun _ h ↦ h j t
  have hbad : MeasurableSet[ℱ 0] (badSet μ B) := hnull _ (badSet_null hB)
  refine ⟨fun j ↦ ⟨(hB.brownian j).toIsPreBrownianReal.congr (fun t ↦ (hmod j t).symm),
    .of_forall fun ω ↦ sourceVersion_continuous j ω⟩, fun j t ↦ ?_, ?_, fun s ↦ ?_⟩
  · exact StronglyMeasurable.ite (ℱ.mono zero_le _ hbad) stronglyMeasurable_const (hB.adapted j t)
  · exact hB.joint_independent.congr fun j ↦ hae.mono fun ω h ↦ (funext fun t ↦ h j t).symm
  · rw [Indep_iff]
    intro t1 t2 h1 h2
    obtain ⟨C, hC, rfl⟩ := h2
    have hind := hB.future_independent s
    rw [Indep_iff] at hind
    have hi := hind _ _ h1 ⟨C, hC, rfl⟩
    have he : (fun ω (p : J × ℝ≥0) ↦ sourceVersion μ B p.1 (s + p.2) ω -
        sourceVersion μ B p.1 s ω) ⁻¹' C =ᵐ[μ]
        (fun ω (p : J × ℝ≥0) ↦ B p.1 (s + p.2) ω - B p.1 s ω) ⁻¹' C := by
      filter_upwards [hae] with ω h
      change ((fun p : J × ℝ≥0 ↦ sourceVersion μ B p.1 (s + p.2) ω -
        sourceVersion μ B p.1 s ω) ∈ C) = _
      simp only [h]
      rfl
    rw [measure_congr (EventuallyEqSet.inter EventuallyEq.rfl he), measure_congr he]
    exact hi

end Version

variable {A J : Type*} [Fintype A] [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] {Z : Type*} [MeasurableSpace Z]

/-- **A presentation**: the world's response to the strict-past actions and to its own
randomness, which is drawn at the start. It is bounded on finite horizons for every history,
nonnegative and silent off the sensed contents. -/
structure Presentation (A : Type*) [Fintype A] (N : A → ℕ)
    (sensed : (a : A) → Finset (Fin (N a))) (Z : Type*) [MeasurableSpace Z] where
  emit : ℝ≥0 → ((a : A) → FiniteActionHistory (Fin (N a))) → Z → GroupInput A N
  joint : Measurable (fun p : ℝ≥0 × (ActionHistories A N × Z) ↦
    emit p.1 (fun a ↦ actionPast p.1 (p.2.1 a).val) p.2.2)
  bound : ∀ z (h : ActionHistories A N) (H : ℝ≥0), ∃ U : ℝ, 0 ≤ U ∧ ∀ t ≤ H,
    ‖emit t (fun a ↦ actionPast t (h a).val) z‖ ≤ U
  nonnegative : ∀ t (h : ActionHistories A N) z, 0 ≤ emit t (fun a ↦ actionPast t (h a).val) z
  off_sensed : ∀ t (h : ActionHistories A N) z a i, i ∉ sensed a →
    emit t (fun b ↦ actionPast t (h b).val) z a i = 0

variable {sensed : (a : A) → Finset (Fin (N a))}

/-- The presentation read on a ground, with its randomness known at the start. -/
def Presentation.world (P : Presentation A N sensed Z) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (ζ : Ω → Z) (hζ : Measurable[ℱ 0] ζ) :
    PrimitiveWorld μ ℱ sensed where
  emit t h ω := P.emit t h (ζ ω)
  joint := P.joint.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((hζ.mono (ℱ.le 0) le_rfl).comp (measurable_snd.comp measurable_snd))))
  progressive t := by
    have hz : Measurable[ℱ t] ζ := hζ.mono (ℱ.mono zero_le) le_rfl
    let : MeasurableSpace Ω := ℱ t
    exact P.joint.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (hz.comp (measurable_snd.comp measurable_snd))))
  common_bound := .of_forall fun ω h H ↦ P.bound (ζ ω) h H
  nonnegative t h ω := P.nonnegative t h (ζ ω)
  off_sensed t h ω a i hi := P.off_sensed t h (ζ ω) a i hi

variable (memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J)
  (adm : ∀ a, HSInstanceAdmission (memb a))
  (P : Presentation A N (fun a ↦ (memb a).sensed) Z)

section Canon
variable (ν : Measure (Primitives A N n V Λ Z J)) [hνp : IsProbabilityMeasure ν]

instance canon_isProbability : IsProbabilityMeasure ν.completion :=
  ⟨by rw [Measure.coe_completion]; exact measure_univ⟩

/-- The canonical group: the members and presentation on the canonical ground, entering
with the canonical entering information. -/
def canonGroup (hphys : ∀ᵐ x ∂ν, ∀ a, PhysicalMindState (x.1.1.1 a)) :
    PrimitiveGroup ν.completion (canonFiltration ν) A N n V Λ J where
  member := memb
  admission := adm
  start a p := (toPrim ν p).1.1.1 a
  start_measurable a := ((measurable_pi_apply a).comp (measurable_fst.comp
    (measurable_fst.comp (canonEntering_adapted ν 0)))).stronglyMeasurable
  start_physical a := hphys.mono fun _ h ↦ h a
  release a p := (toPrim ν p).1.1.2.1 a
  release_measurable a := (measurable_pi_apply a).comp (measurable_fst.comp
    (measurable_snd.comp (measurable_fst.comp (canonEntering_adapted ν 0))))
  pulseRemaining a p := (toPrim ν p).1.1.2.2 a
  pulse_measurable a := (measurable_pi_apply a).comp (measurable_snd.comp
    (measurable_snd.comp (measurable_fst.comp (canonEntering_adapted ν 0))))
  world := P.world (fun p ↦ (toPrim ν p).1.2) (measurable_snd.comp (canonEntering_adapted ν 0))

variable (hBc : BrownianFiltration ν.completion (canonFiltration ν) (canonSource ν))

/-- **The canonical run**: the constructed complete native run of the members and
presentation on the canonical ground. It depends on the law of the primitives alone. -/
def canonRun (hphys : ∀ᵐ x ∂ν, ∀ a, PhysicalMindState (x.1.1.1 a)) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hBc :=
  A897NativeProbability.LocalComplete.completeRun (canon_null ν)
    (canonGroup memb adm P ν hphys)

theorem canonRun_matches (hphys : ∀ᵐ x ∂ν, ∀ a, PhysicalMindState (x.1.1.1 a)) :
    Matches (canonGroup memb adm P ν hphys) (canonRun memb adm P ν hBc hphys) where
  floor := A897NativeProbability.LocalComplete.complete_floorOnly _
  member _ := rfl
  release _ := rfl
  pulse _ := rfl
  start := (A784CutWellPosed.canonicalRun (hB := hBc) (canon_null ν)
    (canonGroup memb adm P ν hphys)).initial
  world := .of_forall fun p _ _ ht ↦
    (A784CutWellPosed.canonicalRun (hB := hBc) (canon_null ν)
      (canonGroup memb adm P ν hphys)).rawInput_horizon ht p

end Canon

section Actual
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- **The primitives of a complete experiment**: its entering information, the presentation's
randomness and the continuous version of its source paths. -/
def primitives (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (ζ : Ω → Z) (ω : Ω) : Primitives A N n V Λ Z J :=
  ((entering E.observed ω, ζ ω),
    fun j ↦ pathCode (sourceVersion μ B j) (sourceVersion_continuous j) ω)

/-- The experiment receives the presentation's response to its own actions. -/
structure Presented (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (P : Presentation A N (fun a ↦ (memb a).sensed) Z) (ζ : Ω → Z) : Prop where
  member : ∀ a, E.observed.member a = memb a
  floor : A674GeneralNoise.FloorOnly E
  zeta : Measurable[ℱ 0] ζ
  input : ∀ᵐ ω ∂μ, ∀ H t : ℝ≥0, t ≤ H → E.observed.input t ω =
    P.emit t (fun a ↦ actionPast t (E.observed.records H ω a false).val) (ζ ω)

variable [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {ζ : Ω → Z}

include hnull in
theorem primitives_measurable (hζ : Measurable[ℱ 0] ζ) : Measurable (primitives E ζ) := by
  have hv := sourceVersion_brownian hB hnull
  refine (((entering_measurable E.observed).mono (ℱ.le 0) le_rfl).prodMk
    (hζ.mono (ℱ.le 0) le_rfl)).prodMk (Measurable.of_eval fun j ↦ ?_)
  exact measurable_pathCode (fun t ↦ (hv.adapted j t)) (sourceVersion_continuous j)

theorem primitives_entering (hζ : Measurable[ℱ 0] ζ) :
    Measurable[ℱ 0] (fun ω ↦ (primitives E ζ ω).1) :=
  (entering_measurable E.observed).prodMk hζ

include hnull in
theorem primitives_source (j : J) (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω ↦ (primitives E ζ ω).2 j t) :=
  ((sourceVersion_brownian hB hnull).adapted j t).measurable

theorem primitives_mod : ∀ᵐ ω ∂μ, ∀ j t, (primitives E ζ ω).2 j t = B j t ω :=
  sourceVersion_ae hB

/-- The joint law of the primitives. -/
abbrev primLaw (μ : Measure Ω) (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V)
    (Λ := Λ) hB) (ζ : Ω → Z) : Measure (Primitives A N n V Λ Z J) :=
  μ.map (primitives E ζ)

include hnull in
theorem primLaw_physical (hζ : Measurable[ℱ 0] ζ) :
    ∀ᵐ x ∂(primLaw μ E ζ), ∀ a, PhysicalMindState (x.1.1.1 a) := by
  have hmeas : MeasurableSet
      {x : Primitives A N n V Λ Z J | ∀ a, PhysicalMindState (x.1.1.1 a)} := by
    have hst : ∀ a, Measurable fun x : Primitives A N n V Λ Z J ↦ x.1.1.1 a := fun a ↦
      (measurable_pi_apply a).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
    simp only [ofPred_forall, PhysicalMindState, ofPred_and]
    refine MeasurableSet.iInter fun a ↦ (MeasurableSet.iInter fun i ↦ ?_).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦ ?_)
    · exact measurableSet_le measurable_const ((measurable_pi_apply _).comp (hst a))
    · exact measurableSet_le measurable_const ((measurable_pi_apply _).comp (hst a))
  rw [primLaw, ae_map_iff (primitives_measurable hnull hζ).aemeasurable hmeas]
  filter_upwards [E.observed.physical] with ω h a
  exact h a 0

include hnull in
theorem primLaw_brownian (hζ : Measurable[ℱ 0] ζ) :
    BrownianFiltration (primLaw μ E ζ).completion (canonFiltration (primLaw μ E ζ))
      (canonSource (primLaw μ E ζ)) :=
  canon_brownian (primLaw μ E ζ) hnull (primitives_measurable hnull hζ) rfl
    (primitives_entering hζ) (primitives_source hnull) primitives_mod hB

/-- The group of an experiment under a presentation. -/
def experimentGroup (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (ζ : Ω → Z) (hζ : Measurable[ℱ 0] ζ) : PrimitiveGroup μ ℱ A N n V Λ J where
  member := memb
  admission := adm
  start a := E.observed.path a 0
  start_measurable a := E.observed.adapted a 0
  start_physical a := E.observed.physical.mono fun _ h ↦ h a 0
  release := E.observed.release
  release_measurable := E.observed.release_measurable
  pulseRemaining := E.observed.pulseRemaining
  pulse_measurable := E.observed.pulse_measurable
  world := P.world ζ hζ

include hnull in
/-- **The run's law is a function of its primitives.** A complete experiment presented by `P`
is, almost surely, the canonical run of its members and presentation at its own primitives:
the whole path and both native records. The canonical run depends only on the members, the
presentation and the joint law of the primitives. -/
theorem path_eq_canonRun (hP : Presented memb E P ζ) :
    ∀ᵐ ω ∂μ, (∀ a t, E.observed.path a t ω =
      (canonRun memb adm P (primLaw μ E ζ)
        (primLaw_brownian hnull hP.zeta) (primLaw_physical hnull hP.zeta)).observed.path a t
        (toCanon (primLaw μ E ζ) (primitives E ζ) ω)) ∧
      ∀ H a, E.observed.records H ω a =
        (canonRun memb adm P (primLaw μ E ζ)
          (primLaw_brownian hnull hP.zeta) (primLaw_physical hnull hP.zeta)).observed.records
          H (toCanon (primLaw μ E ζ) (primitives E ζ) ω) a := by
  have hΦ := primitives_measurable (E := E) hnull hP.zeta
  have hMP : MeasurePreserving (toCanon (primLaw μ E ζ) (primitives E ζ)) μ
      (primLaw μ E ζ).completion :=
    measurePreserving_toCanon (primLaw μ E ζ) hnull hΦ rfl
  have hMs := canonRun_matches memb adm P (primLaw μ E ζ) (primLaw_brownian hnull hP.zeta)
    (primLaw_physical hnull hP.zeta)
  have hle : ∀ t, A897RecallCompletion.pullFiltration (canonFiltration (primLaw μ E ζ))
      (toCanon (primLaw μ E ζ) (primitives E ζ)) hMP.measurable t ≤ ℱ t := fun t ↦
    comap_canon_le (primLaw μ E ζ) hnull hΦ rfl (primitives_entering hP.zeta)
      (primitives_source hnull) t
  have hBv : BrownianFiltration μ ℱ (fun j t ω ↦
      canonSource (primLaw μ E ζ) j t (toCanon (primLaw μ E ζ) (primitives E ζ) ω)) :=
    sourceVersion_brownian hB hnull
  have hmod : ∀ j t, (fun ω ↦ canonSource (primLaw μ E ζ) j t
      (toCanon (primLaw μ E ζ) (primitives E ζ) ω)) =ᵐ[μ] B j t := fun j t ↦
    (sourceVersion_ae hB).mono fun _ h ↦ h j t
  let Es := canonRun memb adm P (primLaw μ E ζ) (primLaw_brownian hnull hP.zeta)
    (primLaw_physical hnull hP.zeta)
  let E₂ := completeExperiment_enlarge hle hBv
    (A897RecallCompletion.completeExperiment_pullback Es hMP)
  let E₁ := completeExperiment_modify hBv hmod E
  let G := experimentGroup memb adm P E ζ hP.zeta
  have hM₁ : Matches G E₁ :=
    { floor := floorOnly_modify hBv hmod E hP.floor
      member := hP.member
      release := fun _ ↦ rfl
      pulse := fun _ ↦ rfl
      start := .of_forall fun _ _ ↦ rfl
      world := hP.input }
  have hM₂ : Matches G E₂ :=
    { floor := floorOnly_enlarge hle hBv _
        (A897RecallCompletion.floorOnly_pullback Es hMP hMs.floor)
      member := fun _ ↦ rfl
      release := fun _ ↦ rfl
      pulse := fun _ ↦ rfl
      start := hMP.quasiMeasurePreserving.ae hMs.start
      world := hMP.quasiMeasurePreserving.ae hMs.world }
  filter_upwards [experiments_unique hnull hM₁ hM₂] with ω h
  exact ⟨h.1, h.2⟩

end Actual

end
end MindFormal.A914PrimitiveLaw
