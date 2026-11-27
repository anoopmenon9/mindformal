/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1626RecallRestart.FixedTransition
import MindFormal.Run.A1553NativeStopping.Restart

set_option linter.style.header false

namespace MindFormal.A1626RecallRestart.Fixed
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
  A764RetentionMonotone A1067NativeFlowKernel A1553NativeStopping
open scoped NNReal

variable {N n p q m : ℕ} {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  (hI : HSInstanceAdmission I) (anchor : Fin N) (u : Receipt N) (H : ℝ≥0)

def transition : Kernel (State N n p q) (State N n p q) := stateKernel (segment hI anchor u H)

instance transition_markov : IsMarkovKernel (transition hI anchor u H) :=
  stateKernel_markov _

theorem transition_read (f : State N n p q → ℝ) (hf : Measurable f) (z : State N n p q) :
    act (transition hI anchor u H) f z = ∫ y, f y.2 ∂(segment hI anchor u H z) := by
  rw [act, transition, stateKernel, Kernel.map_apply _ measurable_snd,
    integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]

theorem transition_zero (f : State N n p q → ℝ) (hf : Measurable f) (z : State N n p q) :
    act (transition hI anchor u 0) f z = f z := by
  have hm : Measurable (fun w ↦ response hI anchor u 0 (z, w)) :=
    (measurable_response hI anchor u 0).comp measurable_prodMk_left
  have hg : Measurable (fun y : PhasePath 0 N n p q × State N n p q ↦ f y.2) :=
    hf.comp measurable_snd
  rw [transition_read _ _ _ _ _ hf, segment, respond_apply _ (measurable_response ..),
    Kernel.const_apply, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  simp [response]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
  {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  {E : NExp hB N n p q} {anchor u H}
  (P : Preparation E anchor) (hmem : E.observed.member () = I)
  (floor : A674GeneralNoise.FloorOnly E) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
  (c : ℝ≥0) (hu : Prescribed E c H u)

include P hmem floor hnull hu in
/-- Given the entire original filtration, this physical segment has the same kernel at the
printed entering state for every cut, starting law and probability space. -/
theorem segment_edge :
    EdgeLaw (F c) μ (stateAt P c) (fun ω ↦ (cutPath E c H ω, stateAt P (c + H) ω))
      (segment hI anchor u H) := by
  let τ := fun _ : Ω ↦ c
  let hc := const_stopping (ℱ := F) c
  let Y := BrownianFiltration.continuousFuture B τ
  have hy : Measurable Y := hB.continuousFuture_measurable hnull hc
  have hd : originalDrivers μ (cutBrownian B τ) =ᵐ[μ] Y :=
    (originalDrivers_at_cut (hB := hB) hc).trans (NativePreparation.phaseDrivers_future hB)
  have hind : Indep (MeasurableSpace.comap Y inferInstance) (F c) μ := by
    simpa only [hc, const_stopping, IsStoppingTime.measurableSpace_const] using
      hB.continuousFuture_indep hc
  have hl : μ.map Y = wienerBankLaw m :=
    (Measure.map_congr hd.symm).trans (originalDrivers_law (cut_brownian_ground hB hc)
      (cut_null hc hnull))
  have hx := state_known P c
  have he := EdgeLaw.of_indep (F.le c) hx hy hind
  rw [hl] at he
  apply (he.respond (hx.mono (F.le c) le_rfl) hy (measurable_response hI anchor u H)).congr_ae
  filter_upwards [response_original hI P hmem floor hnull c hu, hd] with ω hr hw
  exact (congrArg (fun w ↦ response hI anchor u H (stateAt P c ω, w)) hw.symm).trans hr

include P hmem floor hnull hu in
theorem segment_read {g : PhasePath H N n p q × State N n p q → ℝ} (hg : BoundedRead g) :
    μ[(fun ω ↦ g (cutPath E c H ω, stateAt P (c + H) ω)) | F c] =ᵐ[μ]
      fun ω ↦ ∫ y, g y ∂(segment hI anchor u H (stateAt P c ω)) :=
  edge_read (F.le c) (state_known P c) ((measurable_cutPath E c H).prodMk
    ((state_known P (c + H)).mono (F.le _) le_rfl)) (segment_edge hI P hmem floor hnull c hu) hg

include P hmem floor hnull hu in
/-- (B16.5) for every bounded measurable read of the complete printed state. -/
theorem boundary_read {f : State N n p q → ℝ} (hf : BoundedRead f) :
    μ[(fun ω ↦ f (stateAt P (c + H) ω)) | F c] =ᵐ[μ]
      fun ω ↦ act (transition hI anchor u H) f (stateAt P c ω) := by
  have hg : BoundedRead (fun y : PhasePath H N n p q × State N n p q ↦ f y.2) :=
    ⟨hf.1.comp measurable_snd, hf.2.imp fun _ hb y ↦ hb y.2⟩
  simpa only [transition_read _ _ _ _ f hf.1] using segment_read hI P hmem floor hnull c hu hg

end
end MindFormal.A1626RecallRestart.Fixed
