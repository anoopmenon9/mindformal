/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1626RecallRestart.Cut
import MindFormal.Tools.A1626RecallRestart.Disintegration
import MindFormal.Tools.A1626RecallRestart.WorldData
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option maxSynthPendingDepth 8

/-! The state-kernel form of the cut identity on an actual prescribed stretch. The raw
joint law is disintegrated before the native response is applied. -/

namespace MindFormal.A1626RecallRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A759CompleteRestart A764RetentionMonotone
  A784CutWellPosed
open scoped NNReal

variable {Ω A J Z D W : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [MeasurableSpace Z] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
  [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def carried (c : ℝ≥0) (z : Ω → Z) (ω : Ω) := (infoAt E.observed c ω, z ω)

def jointDraw (μ : Measure Ω) [IsProbabilityMeasure μ] (B : J → ℝ≥0 → Ω → ℝ) (c : ℝ≥0)
    (world : Ω → D) (ω : Ω) := (innovations μ B c ω, world ω)

def outgoing (c L : ℝ≥0) (out : Ω → W) (ω : Ω) :=
  (stretchRecord (elapsed E c).observed L ω, out ω)

/-- The canonical joint driver kernel realizes the full-past law. A jointly measurable
response recovers the actual native record and world memory. Its pushforward gives (B16.5)
for every bounded measurable read. All identifications are under the actual run law. -/
def StateKernelAt (c L : ℝ≥0) (z : Ω → Z) (world : Ω → D) (out : Ω → W) : Prop :=
  let X := carried E c z
  let Y := jointDraw μ B c world
  let k := condDistrib Y X μ
  EdgeLaw (ℱ c) μ X Y k ∧
    ∃ R : (MindsEntering A N n V Λ × Z) × (SourcesC J × D) → StretchRecord A N n V Λ × W,
      Measurable R ∧ outgoing E c L out =ᵐ[μ] (fun ω ↦ R (X ω, Y ω)) ∧
      (∀ f : StretchRecord A N n V Λ × W → ℝ, BoundedRead f →
        μ[(fun ω ↦ f (outgoing E c L out ω)) | ℱ c] =ᵐ[μ]
          fun ω ↦ ∫ y, f y ∂(respond k R (X ω))) ∧
      ∀ f : MindsEntering A N n V Λ × W → ℝ, BoundedRead f →
        μ[(fun ω ↦ f (infoAt E.observed (c + L) ω, out ω)) | ℱ c] =ᵐ[μ]
          fun ω ↦ ∫ y, f (y.1.2, y.2) ∂(respond k R (X ω))

variable [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

include hnull in
/-- Exact conditions on a chosen encoding of the world's data. The physical response is
constructed from the equations. Necessity follows by projecting any such response. -/
theorem stateKernel_iff (floor : A674GeneralNoise.FloorOnly E) (c L : ℝ≥0) {v : GroupInput A N}
    (hv : Admissible (fun a ↦ (E.observed.member a).sensed) (fun _ ↦ v))
    (hin : ∀ᵐ ω ∂μ, ∀ t < L, E.observed.input (c + t) ω = v)
    (z : Ω → Z) (hz : Measurable[ℱ c] z) (world : Ω → D) (hd : Measurable world)
    (out : Ω → W) (hw : Measurable out) :
    StateKernelAt E c L z world out ↔
      Predictive (ℱ c) μ (carried E c z) (jointDraw μ B c world) ∧
      WorldReadable μ (fun ω ↦ (carried E c z ω, jointDraw μ B c world ω)) out := by
  let X := carried E c z
  let Y := jointDraw μ B c world
  let k := condDistrib Y X μ
  have hX : Measurable[ℱ c] X := (A775KilledProbe.info_known E.observed c).fst.prodMk hz
  have hXm := hX.mono (ℱ.le c) le_rfl
  have hY : Measurable Y := (innovations_measurable (hB := hB) hnull c).prodMk hd
  have ho : Measurable (outgoing E c L out) :=
    (measurable_stretchRecord (elapsed E c).observed L).prodMk hw
  constructor
  · rintro ⟨he, R, hm, ha, _⟩
    refine ⟨(predictive_iff hXm hY).mpr ⟨k, inferInstance, he⟩,
      worldReadable_iff.mpr ⟨fun p ↦ (R p).2, hm.snd, ?_⟩⟩
    exact ha.mono fun ω h ↦ congrArg Prod.snd h
  · rintro ⟨hp, hw'⟩
    have he := predictive_edge hXm hY hp
    obtain ⟨update, hu, heu⟩ := worldReadable_iff.mp hw'
    obtain ⟨phys, hm, hphys⟩ := cut_response E hnull floor c L hv hin
    let R (p : (MindsEntering A N n V Λ × Z) × (SourcesC J × D)) :=
      (phys (p.1.1, p.2.1), update p)
    have hR : Measurable R := (hm.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk hu
    have ha : outgoing E c L out =ᵐ[μ] fun ω ↦ R (X ω, Y ω) := by
      filter_upwards [hphys, heu] with ω h₁ h₂ using Prod.ext h₁ h₂
    have : IsMarkovKernel (respond k R) := respond_markov k hR
    have hreads (f : StretchRecord A N n V Λ × W → ℝ) (hf : BoundedRead f) :=
      edge_read (ℱ.le c) hX ho ((he.respond hXm hY hR).congr_ae ha.symm) hf
    refine ⟨he, R, hR, ha, hreads, fun f hf ↦ ?_⟩
    let g (y : StretchRecord A N n V Λ × W) := f (y.1.2, y.2)
    have hg : BoundedRead g := ⟨hf.1.comp (measurable_fst.snd.prodMk measurable_snd),
      hf.2.imp fun _ h y ↦ h (y.1.2, y.2)⟩
    simpa only [g, outgoing, cut_endpoint] using hreads g hg

include hnull in
/-- When the data include the actual updated world memory, only predictive sufficiency remains. -/
theorem complete_data_iff (floor : A674GeneralNoise.FloorOnly E) (c L : ℝ≥0) {v : GroupInput A N}
    (hv : Admissible (fun a ↦ (E.observed.member a).sensed) (fun _ ↦ v))
    (hin : ∀ᵐ ω ∂μ, ∀ t < L, E.observed.input (c + t) ω = v)
    (z : Ω → Z) (hz : Measurable[ℱ c] z) (world : Ω → D) (hd : Measurable world)
    (out : Ω → W) (hw : Measurable out) :
    StateKernelAt E c L z (fun ω ↦ (world ω, out ω)) out ↔
      Predictive (ℱ c) μ (carried E c z) (jointDraw μ B c fun ω ↦ (world ω, out ω)) := by
  rw [stateKernel_iff E hnull floor c L hv hin z hz _ (hd.prodMk hw) out hw]
  refine and_iff_left (worldReadable_iff.mpr ⟨fun p ↦ p.2.2.2, measurable_snd.snd.snd, ?_⟩)
  exact Filter.EventuallyEq.rfl

end
end MindFormal.A1626RecallRestart
