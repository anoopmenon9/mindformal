/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1626RecallRestart.FixedEdge
import MindFormal.Run.A1626RecallRestart.Recall

set_option linter.style.header false

namespace MindFormal.A1626RecallRestart.Fixed
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld A759CompleteRestart
  A764RetentionMonotone
  A775KilledProbe A760RecallComparison A1553NativeStopping A1067NativeFlowKernel
open scoped NNReal

variable {N n p q m : ℕ} {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  (hI : HSInstanceAdmission I) (cue ans : Fin N) (α : ℝ) (level H : ℝ≥0)

/-- The test presents a constant amount at the sensed cue and zero at every other port. -/
def cueInput (cue : Fin N) (level : ℝ≥0) : Receipt N :=
  ⟨fun i ↦ if i = cue then level else 0, fun i ↦ by
    change 0 ≤ if i = cue then (level : ℝ) else 0
    split <;> positivity⟩

def hits (ans : Fin N) (α : ℝ) (H : ℝ≥0) : Set (PhasePath H N n p q) :=
  {P | ∃ t ≤ H, α ≤ mindActivity (P (phaseTime H t)) ans}

theorem hits_measurable : MeasurableSet (hits (n := n) (p := p) (q := q) ans α H) := by
  let X := fun t (P : PhasePath H N n p q) ↦ mindActivity (P (phaseTime H t)) ans
  have hm (t : ℝ≥0) : Measurable (X t) := by
    have hv : Measurable (fun P : PhasePath H N n p q ↦ P (phaseTime H t)) :=
      (continuous_eval_const _).measurable
    exact (measurable_pi_apply (Sum.inr (Sum.inl ans))).comp hv
  have ha : StronglyAdapted (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace
      (PhasePath H N n p q))) X := fun t ↦ (hm t).stronglyMeasurable
  have hc (P : PhasePath H N n p q) : Continuous (fun t ↦ X t P) :=
    (continuous_apply _).comp (P.continuous.comp (continuous_phaseTime H))
  have he : hits (n := n) (p := p) (q := q) ans α H = {P | levelHit X α P ≤ H} :=
    Set.ext fun P ↦ (levelHit_le_iff (hc P) α H).symm
  rw [he]
  exact (isStoppingTime_levelHit ha hc α).measurableSet_le H

def killed : Kernel (State N n p q) (State N n p q) :=
  kill (segment hI cue (cueInput cue level) H) (hits_measurable ans α H)

def success (z : State N n p q) : ℝ := 1 - (killed hI cue ans α level H z).real univ

theorem killed_mass (z : State N n p q) : killed hI cue ans α level H z univ ≤ 1 := by
  rw [killed, kill_apply _ _ _ MeasurableSet.univ]
  exact prob_le_one

theorem success_eq (z : State N n p q) : success hI cue ans α level H z =
    (segment hI cue (cueInput cue level) H z).real (hits ans α H ×ˢ univ) :=
  one_sub_kill _ _ z

theorem success_bounded : BoundedRead (success hI cue ans α level H) := by
  refine ⟨measurable_const.sub (Kernel.measurable_coe _ MeasurableSet.univ).ennreal_toReal,
    1, fun z ↦ ?_⟩
  rw [success_eq, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem success_one (z : State N n p q) : success hI cue ans α level H z =
    1 - act (killed hI cue ans α level H) (fun _ ↦ 1) z := by simp [success, act]

private theorem driver_chance (z : State N n p q) : success hI cue ans α level H z =
    (wienerBankLaw m).real {w | curve hI cue (cueInput cue level) H z w ∈ hits ans α H} := by
  have hm : Measurable (fun w ↦ response hI cue (cueInput cue level) H (z, w)) :=
    (measurable_response ..).comp measurable_prodMk_left
  rw [success_eq, Measure.real, segment, respond_apply _ (measurable_response ..),
    Kernel.const_apply, Measure.map_apply hm ((hits_measurable ans α H).prod MeasurableSet.univ),
    Measure.real]
  congr 2
  ext w
  exact and_iff_left (mem_univ _)

theorem aware (z : State N n p q) (hz : α ≤ mindActivity z.1 ans) :
    success hI cue ans α level H z = 1 := by
  rw [driver_chance]
  have he : {w | curve hI cue (cueInput cue level) H z w ∈ hits ans α H} = univ := by
    apply eq_univ_of_forall
    intro w
    exact ⟨0, zero_le, by rwa [curve_start]⟩
  simp [he]

theorem success_zero (z : State N n p q) : success hI cue ans α level 0 z =
    if α ≤ mindActivity z.1 ans then 1 else 0 := by
  split_ifs with ha
  · exact aware hI cue ans α level 0 z ha
  rw [driver_chance]
  have he : {w | curve hI cue (cueInput cue level) 0 z w ∈ hits ans α 0} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro w ⟨t, ht, haw⟩
    rw [nonpos_iff_eq_zero.mp ht, curve_start] at haw
    exact ha haw
  simp [he]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  {E : NExp hB N n p q}

theorem hits_actual (c : ℝ≥0) (ω : Ω) :
    cutPath E c H ω ∈ hits ans α H ↔ ω ∈ probeHit E () ans c H α := by
  constructor <;> rintro ⟨t, ht, hα⟩ <;> refine ⟨t, ht, ?_⟩
  · rwa [cutPath_eval _ _ _ _ ht] at hα
  · rwa [cutPath_eval _ _ _ _ ht]

variable [F.IsRightContinuous] {cue H level}
  (P : Preparation E cue) (hmem : E.observed.member () = I)
  (floor : A674GeneralNoise.FloorOnly E) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
  (c : ℝ≥0) (hu : Prescribed E c H (cueInput cue level))

include P hmem floor hnull hu in
/-- (B16.1) with strict survival throughout the closed interval and the full moving endpoint. -/
theorem killed_read {f : State N n p q → ℝ} (hf : BoundedRead f) :
    μ[(probeHit E () ans c H α)ᶜ.indicator (fun ω ↦ f (stateAt P (c + H) ω)) | F c] =ᵐ[μ]
      fun ω ↦ act (killed hI cue ans α level H) f (stateAt P c ω) := by
  let S := (hits (n := n) (p := p) (q := q) ans α H)ᶜ ×ˢ (univ : Set (State N n p q))
  have hS : MeasurableSet S := (hits_measurable ans α H).compl.prod MeasurableSet.univ
  let g := S.indicator (fun y ↦ f y.2)
  obtain ⟨C, hC⟩ := hf.2
  have hg : BoundedRead g := by
    refine ⟨(hf.1.comp measurable_snd).indicator hS, max C 0, fun y ↦ ?_⟩
    by_cases hy : y ∈ S
    · exact (by simpa only [g, indicator_of_mem hy] using (hC y.2).trans (le_max_left C 0))
    · simp [g, indicator_of_notMem hy]
  have he (ω : Ω) : g (cutPath E c H ω, stateAt P (c + H) ω) =
      (probeHit E () ans c H α)ᶜ.indicator (fun ω ↦ f (stateAt P (c + H) ω)) ω := by
    have he : (cutPath E c H ω, stateAt P (c + H) ω) ∈ S ↔ ω ∈ (probeHit E () ans c H α)ᶜ :=
      (and_iff_left (mem_univ _)).trans (not_congr (hits_actual ans α H c ω))
    by_cases h : ω ∈ (probeHit E () ans c H α)ᶜ
    · exact (indicator_of_mem (he.mpr h) _).trans 
        (indicator_of_mem h (fun ω ↦ f (stateAt P (c + H) ω))).symm
    · exact (indicator_of_notMem (he.not.mpr h) _).trans (indicator_of_notMem h _).symm
  have hq (z : State N n p q) : act (killed hI cue ans α level H) f z =
      ∫ y, g y ∂(segment hI cue (cueInput cue level) H z) := by
    rw [act, killed, kill, Kernel.map_apply _ measurable_snd, Kernel.restrict_apply,
      integral_map measurable_snd.aemeasurable hf.1.aestronglyMeasurable]
    exact (integral_indicator hS).symm
  simpa only [he, hq] using segment_read hI P hmem floor hnull c hu hg

include P hmem floor hnull hu in
theorem success_conditional :
    μ[(probeHit E () ans c H α).indicator (1 : Ω → ℝ) | F c] =ᵐ[μ]
      fun ω ↦ success hI cue ans α level H (stateAt P c ω) := by
  have h := killed_read hI ans α P hmem floor hnull c hu
    (f := fun _ ↦ (1 : ℝ)) ⟨measurable_const, 1, fun _ ↦ by simp⟩
  have hs := success_from_survival μ F _ (probeHit_measurable E () ans c H α) c
  filter_upwards [h, hs] with ω hω hsω
  rw [hsω, success_one, ← hω]
  rfl

end
end MindFormal.A1626RecallRestart.Fixed
