/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A775KilledProbe.Products
import Mathlib.Probability.Kernel.CondDistrib
set_option linter.style.header false

/-! Disintegration of the primitive draws at a cut. Selecting a past event tests whether
the information discarded from the state changes their joint conditional law. -/

namespace MindFormal.A1626RecallRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory A759CompleteRestart A764RetentionMonotone

variable {Ω S D T : Type*} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D] [MeasurableSpace T]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- No selection using the full past changes the distribution of the primitive draws
conditional on the retained state. Both distributions are computed from the actual law. -/
def Predictive (G : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ]
    (X : Ω → S) (draw : Ω → D) : Prop :=
  ∀ F, MeasurableSet[G] F →
    condDistrib draw X (μ.restrict F) =ᵐ[(μ.restrict F).map X] condDistrib draw X μ

theorem predictive_edge {X : Ω → S} {draw : Ω → D} (hX : Measurable X)
    (hd : Measurable draw) (h : Predictive G μ X draw) :
    EdgeLaw G μ X draw (condDistrib draw X μ) := fun F hF ↦
  (condDistrib_ae_eq_iff_measure_eq_compProd (μ := μ.restrict F) hX.aemeasurable
    hd.aemeasurable _).mp (h F hF)

/-- Predictive sufficiency is necessary even if another version of the driver kernel is used. -/
theorem predictive_iff {X : Ω → S} {draw : Ω → D} (hX : Measurable X) (hd : Measurable draw) :
    Predictive G μ X draw ↔ ∃ k : Kernel S D, IsMarkovKernel k ∧ EdgeLaw G μ X draw k := by
  constructor
  · intro h
    exact ⟨_, inferInstance, predictive_edge hX hd h⟩
  · rintro ⟨k, hk, h⟩ F hF
    have hall := condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hd.aemeasurable h.joint
    have hle : (μ.restrict F).map X ≤ μ.map X :=
      Measure.map_mono_of_aemeasurable Measure.restrict_le_self hX.aemeasurable
    exact (condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hd.aemeasurable (h F hF)).trans
      (ae_mono hle hall.symm)

/-- The full-past conditional expectation of a bounded read under a retained-state kernel. -/
theorem edge_read (hG : G ≤ mΩ) {X : Ω → S} {Y : Ω → T} (hX : Measurable[G] X)
    (hY : Measurable Y) {k : Kernel S T} [IsMarkovKernel k] (he : EdgeLaw G μ X Y k)
    {f : T → ℝ} (hf : BoundedRead f) :
    μ[(fun ω ↦ f (Y ω)) | G] =ᵐ[μ] fun ω ↦ ∫ y, f y ∂(k (X ω)) := by
  have hm := hf.1.stronglyMeasurable.integral_kernel (κ := k)
  have hXm := hX.mono hG le_rfl
  obtain ⟨C, hC⟩ := hf.2
  have hb (x : S) : ‖∫ y, f y ∂(k x)‖ ≤ C :=
    by simpa only [Real.norm_eq_abs] using A764RetentionMonotone.abs_integral_le (μ := k x) hC
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG
    ((hf.integrable (μ.map Y)).comp_measurable hY) (fun s _ _ ↦ ?_) (fun F hF _ ↦ ?_)
    (hm.comp_measurable hX).aestronglyMeasurable).symm
  · exact (Integrable.of_bound (hm.comp_measurable hXm).aestronglyMeasurable C
      (.of_forall fun ω ↦ hb (X ω))).integrableOn
  · exact (A775KilledProbe.edgeLaw_setIntegral he hXm hY hF
      (hf.1.comp measurable_snd) (fun p ↦ hC p.2)).symm

end
end MindFormal.A1626RecallRestart
