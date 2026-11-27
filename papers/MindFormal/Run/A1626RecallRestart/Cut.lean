/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1626RecallRestart.NativeResponse
import MindFormal.Run.A1553NativeStopping.CutExperiment
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-! The finite stretch on the original run. Its entering state and original increments are
identified on the same samples. Its outgoing clocks use the original absolute-time convention. -/

namespace MindFormal.A1626RecallRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
  A764RetentionMonotone A784CutWellPosed A1553NativeStopping
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Reify the actual elapsed native equations using the realized progressive receipt.
This auxiliary presentation reads only the receipt actually emitted at each time. -/
def elapsed (c : ℝ≥0) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
      (cut_brownian_ground hB (const_stopping (ℱ := ℱ) c)) where
  observed := cutObserved E.observed (const_stopping c)
  admitted := E.admitted
  equations := cutEquations (const_stopping c) E.equations c (fun _ ↦ le_rfl)
  normal := cutNormal (const_stopping c) E.normal
  receipts := by
    let r := cutObserved E.observed (const_stopping (ℱ := ℱ) c)
    refine ⟨fun t _ ω ↦ r.input t ω, fun H ↦ ?_, fun _ _ ↦ rfl⟩
    have hp := (r.input_progressive H).measurable
    let : MeasurableSpace Ω := cutFiltration (const_stopping (ℱ := ℱ) c) H
    exact hp.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

def innovations (μ : Measure Ω) [IsProbabilityMeasure μ] (B : J → ℝ≥0 → Ω → ℝ) (c : ℝ≥0) :
    Ω → SourcesC J := sourcePaths μ (cutBrownian B (fun _ ↦ c))

include hB in
theorem innovations_original (c : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ j t, innovations μ B c ω j t = B j (c + t) ω - B j c ω := by
  filter_upwards [A914PrimitiveLaw.sourceVersion_ae (cut_brownian_ground hB (const_stopping c)),
    cutBrownian_original hB (fun _ ↦ c)] with ω h₁ h₂ j t using (h₁ j t).trans (h₂ j t)

theorem cut_endpoint (c L : ℝ≥0) (ω : Ω) :
    (stretchRecord (elapsed E c).observed L ω).2 = infoAt E.observed (c + L) ω :=
  A775KilledProbe.endEntering_cut E.observed (const_stopping c) (fun _ ↦ L) ω

variable [ℱ.IsRightContinuous]
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

omit [ℱ.IsRightContinuous] in
include hB hnull in
theorem innovations_measurable (c : ℝ≥0) : Measurable (innovations μ B c) := by
  have hc := cut_brownian_ground hB (const_stopping (ℱ := ℱ) c)
  have hv := A914PrimitiveLaw.sourceVersion_brownian hc (cut_null (const_stopping c) hnull)
  exact Measurable.of_eval fun j ↦ measurable_pathCode (fun t ↦ hv.adapted j t)
    (A914PrimitiveLaw.sourceVersion_continuous j)

include hnull in
theorem cut_response (floor : A674GeneralNoise.FloorOnly E) (c L : ℝ≥0) {v : GroupInput A N}
    (hv : Admissible (fun a ↦ (E.observed.member a).sensed) (fun _ ↦ v))
    (hin : ∀ᵐ ω ∂μ, ∀ t < L, E.observed.input (c + t) ω = v) :
    ∃ R : MindsEntering A N n V Λ × SourcesC J → StretchRecord A N n V Λ, Measurable R ∧
      ∀ᵐ ω ∂μ, stretchRecord (elapsed E c).observed L ω =
        R (infoAt E.observed c ω, innovations μ B c ω) := by
  have hf : A674GeneralNoise.FloorOnly (elapsed E c) :=
    ⟨floor.activity, floor.upper, floor.links, floor.values⟩
  obtain ⟨R, hR, he⟩ := native_response (cut_null (const_stopping c) hnull)
    (elapsed E c) hv hf L hin
  refine ⟨R, hR, he.mono fun ω h ↦ h.trans ?_⟩
  exact congrArg R (Prod.ext (entering_cut E.observed (const_stopping c) ω) rfl)

end
end MindFormal.A1626RecallRestart
