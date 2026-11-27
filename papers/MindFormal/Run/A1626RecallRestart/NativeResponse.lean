/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1626RecallRestart.Prescribed
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option maxSynthPendingDepth 8

/-! A jointly measurable response to the entering mind and its original continuous sources.
We solve the fixed input on canonical primitive space, take a Borel version, and identify
the path, the two event records and the outgoing state on the actual stretch. -/

namespace MindFormal.A1626RecallRestart
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A759CompleteRestart A699Shared
  A764RetentionMonotone A784CutWellPosed A914PrimitiveLaw
open scoped NNReal

abbrev SourcesC (J : Type*) := J → C(ℝ≥0, ℝ)

/-- Slots of both native event records on one finite horizon. -/
abbrev ClockSlots (A : Type*) (N : A → ℕ) := (a : A) → Bool → ℕ → ActionSlot (Fin (N a))

abbrev StretchRecord (A : Type*) (N n : A → ℕ) (V Λ : A → Type*) :=
  (NativePathSpace A N n V Λ × ClockSlots A N) × MindsEntering A N n V Λ

variable {A J : Type*} [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The true path through the endpoint, extended there by constancy, both inclusive
clock records, and every coordinate needed to enter the next stretch. -/
def stretchRecord (r : ObservedContinuation μ ℱ A N n V Λ J) (L : ℝ≥0) (ω : Ω) :
    StretchRecord A N n V Λ :=
  ((fun a ↦ ⟨fun t ↦ r.path a (min t L) ω, (r.continuous a ω).comp
    (continuous_id.min continuous_const)⟩, fun a c ↦ (r.records L ω a c).val.val), infoAt r L ω)

theorem measurable_stretchRecord (r : ObservedContinuation μ ℱ A N n V Λ J) (L : ℝ≥0) :
    Measurable (stretchRecord r L) := by
  have hr : Measurable (fun ω a c j ↦ (r.records L ω a c).val.val j) := by
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦ Measurable.of_eval fun j ↦ ?_
    exact (measurable_pi_apply j).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply c).comp ((measurable_pi_apply a).comp
        ((r.measurable_records L).mono (ℱ.le L) le_rfl)))))
  refine (Measurable.of_eval (fun a ↦ ContinuousMap.measurable_iff_eval.mpr (fun t ↦ ?_))).prodMk
    hr |>.prodMk (infoAt_measurable r L)
  exact ((r.adapted a (min t L)).measurable.mono (ℱ.le _) le_rfl)

private theorem stretchRecord_eq {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    {μ' : Measure Ω'} {ℱ' : Filtration ℝ≥0 mΩ'}
    (r : ObservedContinuation μ ℱ A N n V Λ J) (r' : ObservedContinuation μ' ℱ' A N n V Λ J)
    (L : ℝ≥0) (ω : Ω) (ω' : Ω') (hm : ∀ a, r.member a = r'.member a)
    (hrel : ∀ a, r.release a ω = r'.release a ω')
    (hpulse : ∀ a, r.pulseRemaining a ω = r'.pulseRemaining a ω')
    (hpath : ∀ a t, t ≤ L → r.path a t ω = r'.path a t ω')
    (hrec : ∀ a, r.records L ω a = r'.records L ω' a) :
    stretchRecord r L ω = stretchRecord r' L ω' := by
  have rel (a : A) (c : Bool) : cutRelease r (fun _ ↦ L) a ω c =
      cutRelease r' (fun _ ↦ L) a ω' c := by
    unfold cutRelease
    dsimp only
    rw [hm a, hrel a, hrec a]
  have pulse (a : A) : cutPulse r (fun _ ↦ L) a ω = cutPulse r' (fun _ ↦ L) a ω' := by
    unfold cutPulse
    dsimp only
    rw [hm a, hpulse a, hrec a]
  exact Prod.ext (Prod.ext (funext fun a ↦ ContinuousMap.ext fun t ↦ hpath a _ (min_le_right _ _))
    (funext fun a ↦ funext fun c ↦ congrArg (fun k : ClockHistories (N a) ↦ (k c).val.val)
      (hrec a))) (Prod.ext (funext fun a ↦ hpath a L le_rfl)
      (Prod.ext (funext fun a ↦ funext (rel a)) (funext pulse)))

variable [Fintype J] [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} [ℱ.IsRightContinuous]
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {v : GroupInput A N} (hv : Admissible (fun a ↦ (E.observed.member a).sensed) (fun _ ↦ v))

/-- The continuous version of the given noise on the same samples. -/
def sourcePaths (μ : Measure Ω) [IsProbabilityMeasure μ] (B : J → ℝ≥0 → Ω → ℝ)
    (ω : Ω) : SourcesC J :=
  fun j ↦ pathCode (sourceVersion μ B j) (sourceVersion_continuous j) ω

private def fixedPresentation : Presentation A N (fun a ↦ (E.observed.member a).sensed) Unit where
  emit _ _ _ := v
  joint := measurable_const
  bound _ _ H := hv.bounded H
  nonnegative t _ _ := hv.nonnegative t
  off_sensed t _ _ := hv.off_sensed t

set_option maxHeartbeats 1200000 in
-- The primitive comparison unfolds the canonical and original grounds at their common samples.
include hnull hv in
/-- One Borel response at the random entering state under its actual law. The canonical
construction keeps the original noise coefficients, entering pulse and remaining releases. -/
theorem native_response (floor : A674GeneralNoise.FloorOnly E) (L : ℝ≥0)
    (hin : ∀ᵐ ω ∂μ, ∀ t < L, E.observed.input t ω = v) :
    ∃ R : MindsEntering A N n V Λ × SourcesC J → StretchRecord A N n V Λ, Measurable R ∧
      ∀ᵐ ω ∂μ, stretchRecord E.observed L ω = R (entering E.observed ω, sourcePaths μ B ω) := by
  let F := programRun hnull E hv
  let P := fixedPresentation E hv
  let unit : Ω → Unit := fun _ ↦ ()
  have hu : Measurable[ℱ 0] unit := measurable_const
  have hP : Presented E.observed.member F P unit :=
    { member := fun _ ↦ rfl
      floor := runOf_floorOnly hnull _ _ (programBound_spec hv)
      zeta := hu
      input := .of_forall fun ω _ t _ ↦ F.receipts.actual t ω }
  let ν := primLaw μ F unit
  have hmp := primitives_measurable (E := F) hnull hu
  let C := canonRun E.observed.member E.admitted P ν (primLaw_brownian hnull hu)
    (primLaw_physical hnull hu)
  let read := stretchRecord C.observed L
  let code : Primitives A N n V Λ Unit J → StretchRecord A N n V Λ := fun x ↦ read x
  have hr : Measurable read := measurable_stretchRecord C.observed L
  have hn : NullMeasurable code ν := fun _ hs ↦ hr hs
  have : ∀ a, StandardBorelSpace (MindState (Fin (N a)) (n a) (V a) (Λ a)) :=
    fun _ ↦ inferInstance
  have : ∀ a, StandardBorelSpace (Fin (N a) → ℝ≥0) := fun _ ↦ inferInstance
  have : ∀ a, StandardBorelSpace (Bool → ℕ → ActionSlot (Fin (N a))) := fun _ ↦ inferInstance
  have : StandardBorelSpace (ClockSlots A N) := StandardBorelSpace.pi_countable
  have : StandardBorelSpace (MindsEntering A N n V Λ) := by unfold MindsEntering; infer_instance
  have hb := hn.aemeasurable
  refine ⟨fun x ↦ hb.mk code ((x.1, ()), x.2),
    hb.measurable_mk.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd), ?_⟩
  have hcan := path_eq_canonRun E.observed.member E.admitted P hnull hP
  have hver := ae_of_ae_map hmp.aemeasurable hb.ae_eq_mk
  have hstart := runOf_initial (hB := hB) hnull _ _ (programBound_spec hv)
  filter_upwards [prescribed_paths E hv hnull floor L hin, hcan, hver, hstart]
    with ω hp hc hbω hs
  let x := primitives F unit ω
  have hEF : stretchRecord E.observed L ω = stretchRecord F.observed L ω := by
    apply stretchRecord_eq E.observed F.observed L ω ω (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) hp
    intro a
    exact carried_congr _ _ _ _ _ _ _ _ _ _ rfl rfl rfl L ω (hp a)
  have hFC : stretchRecord F.observed L ω = code x := by
    exact stretchRecord_eq F.observed C.observed L ω (toCanon ν (primitives F unit) ω)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun a t _ ↦ hc.1 a t) (hc.2 L)
  have hentry : entering F.observed ω = entering E.observed ω :=
    Prod.ext (funext hs) rfl
  exact hEF.trans (hFC.trans (hbω.trans (congrArg (hb.mk code)
    (Prod.ext (Prod.ext hentry rfl) rfl))))

end
end MindFormal.A1626RecallRestart
