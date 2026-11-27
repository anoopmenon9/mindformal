/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.FlowReplay
import MindFormal.Tools.A771GlobalWellPosed.Localization
import MindFormal.Tools.GroupsWorld.RowLinearity

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
  A897RecallCompletion A914PrimitiveLaw A1067NativeFlowKernel
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

section Transport

variable {Ω Ω' I J : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  [Fintype I] [Fintype J] {μ : Measure Ω} {ν : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {F : Filtration ℝ≥0 mΩ} {F' : Filtration ℝ≥0 mΩ'}
  {B : J → ℝ≥0 → Ω → ℝ} {B' : J → ℝ≥0 → Ω' → ℝ}
  (hB : BrownianFiltration μ F B) (hB' : BrownianFiltration ν F' B')
  {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν)
  (hle : ∀ t, (F' t).comap φ ≤ F t)
  (hBs : BrownianFiltration μ F (fun j t ω ↦ B' j t (φ ω)))
  (hmod : ∀ j t, (fun ω ↦ B' j t (φ ω)) =ᵐ[μ] B j t)
  (H : ℝ≥0)

/-- The same predictable row after both transport and inclusion in the actual filtration. -/
private def transportedRow (g : OriginalRow F' ν H J) : OriginalRow F μ H J :=
  enlargeRow (ℱ := pullFiltration F' φ hφ.measurable) hle H (pullRow hφ H g)

private theorem transportedRow_ae (g : OriginalRow F' ν H J) (j : J) :
    transportedRow hφ hle H g j =ᵐ[predMeasure F μ H] (g j) ∘ pullPoint φ :=
  (enlargeScalar_ae hle H (pullScalar hφ H (g j))).trans
    (ae_enlarge hle H (pullScalar_ae hφ H (g j)))

include hBs hmod in
private theorem transportedRow_cont (g : OriginalRow F' ν H J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB H (transportedRow hφ hle H g) t ω =
      rowCont hB' H g t (φ ω) := by
  let hc := pull_brownian hB' hφ
  let l := transportedRow hφ hle H g
  filter_upwards [rowCont_pull hB' hφ H g,
    rowCont_enlarge hc hBs hle H (pullRow hφ H g), rowCont_modify hB hBs hmod H l]
    with ω hp he hm t
  exact (hm t).symm.trans ((he t).trans (hp t))

include hB hB' hφ hle hBs hmod in
/-- A reflected solution transports along the original source realization.
The drift and each full finite loading row are transported as integrands. -/
theorem solution_transport (c : LipschitzCoeff F I J) (d : LipschitzCoeff F' I J)
    (hd : ∀ z x, c.drift z x = d.drift (pullPoint φ z) x)
    (ha : ∀ z x, c.amp z x = d.amp (pullPoint φ z) x)
    (reflect : PathReflection I) {x₀ : Ω' → I → ℝ} {X : ℝ≥0 → Ω' → I → ℝ}
    (hX : d.IsSolution (μ := ν) (T := H) B' reflect x₀ X) :
    c.IsSolution (μ := μ) (T := H) B reflect (x₀ ∘ φ) (fun t ↦ X t ∘ φ) := by
  classical
  rcases hX with ⟨hXc, hXa, hX2, hXe⟩
  let P := pullFiltration F' φ hφ.measurable
  have hleP (t : ℝ≥0) : P t ≤ F t := hle t
  have hPa (t : ℝ≥0) : @Measurable _ _ (P t) (F' t) φ :=
    pull_measurable hφ.measurable t
  have hYc : ∀ ω, Continuous fun t ↦ X t (φ ω) := fun ω ↦ hXc (φ ω)
  have hYa : StronglyAdapted F (fun t ↦ X t ∘ φ) :=
    fun t ↦ ((hXa t).comp_measurable (hPa t)).mono (hle t)
  have pp : @MeasurePreserving _ _ P.predictable F'.predictable
      (pullPoint φ) (predMeasure P μ H) (predMeasure F' ν H) :=
    pullPoint_preserving hφ H
  have lift_ae {Q : (ℝ≥0 × Ω') → Prop} (hQ : ∀ᵐ z ∂predMeasure F' ν H, Q z) :
      ∀ᵐ z ∂predMeasure F μ H, Q (pullPoint φ z) := by
    apply ae_enlarge hleP H
    let : MeasurableSpace (ℝ≥0 × Ω) := P.predictable
    let : MeasurableSpace (ℝ≥0 × Ω') := F'.predictable
    exact pp.quasiMeasurePreserving.ae hQ
  have hY2 : MemLp (fun z : ℝ≥0 × Ω ↦ X z.1 (φ z.2)) 2 (predMeasure F μ H) := by
    apply memLp_of_memLp_trim (predictable_mono hleP)
    rw [predMeasure_trim hleP]
    let : MeasurableSpace (ℝ≥0 × Ω) := P.predictable
    let : MeasurableSpace (ℝ≥0 × Ω') := F'.predictable
    exact hX2.comp_measurePreserving pp
  refine ⟨hYc, hYa, hY2, ?_⟩
  let V := hX2.toLp _
  let Y := hY2.toLp _
  have hYV : ∀ᵐ z ∂predMeasure F μ H, Y z = V (pullPoint φ z) := by
    filter_upwards [hY2.coeFn_toLp, lift_ae hX2.coeFn_toLp] with z hy hv
    exact hy.trans hv.symm
  let rowX (i : I) : OriginalRow F' ν H J :=
    ⟨d.ampLp V i, @Memℓp.all J _ 2 (fun _ ↦ inferInstance) _ _⟩
  let rowY (i : I) : OriginalRow F μ H J :=
    ⟨c.ampLp Y i, @Memℓp.all J _ 2 (fun _ ↦ inferInstance) _ _⟩
  have hrow (i : I) : rowY i = transportedRow hφ hle H (rowX i) := by
    apply Subtype.ext
    funext j
    apply Lp.ext
    filter_upwards [c.coeFn_ampLp Y i j, transportedRow_ae hφ hle H (rowX i) j, hYV,
      lift_ae (d.coeFn_ampLp V i j)]
      with z h₁ h₂ h₃ h₄
    change c.ampLp Y i j z = _
    rw [h₁, h₂, h₃, ha]
    exact h₄.symm
  have hf : StronglyMeasurable[F.predictable] (fun z ↦ c.drift z (Y z)) :=
    c.stronglyMeasurable_drift (Lp.stronglyMeasurable Y).measurable
  have hg' : StronglyMeasurable[F'.predictable] (fun z ↦ d.drift z (V z)) :=
    d.stronglyMeasurable_drift (Lp.stronglyMeasurable V).measurable
  have hg : StronglyMeasurable[F.predictable]
      (fun z ↦ d.drift (pullPoint φ z) (V (pullPoint φ z))) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := P.predictable
    let : MeasurableSpace (ℝ≥0 × Ω') := F'.predictable
    exact (hg'.comp_measurable pp.measurable).mono (predictable_mono hleP)
  have hβ := A771GlobalWellPosed.ae_section_eq_of_ae_eq hf hg
    (by filter_upwards [hYV] with z hz; rw [hz, hd])
  have hdrift : ∀ᵐ ω ∂μ, ∀ t,
      driftPath (fun z ↦ c.drift z (Y z)) H t ω =
        driftPath (fun z ↦ d.drift z (V z)) H t (φ ω) := by
    filter_upwards [hβ] with ω hω t
    unfold driftPath
    apply integral_congr_ae
    exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (min_le_right t H)) hω
  have hito : ∀ᵐ ω ∂μ, ∀ i t, itoVecCont B H (c.ampLp Y i) t ω =
      itoVecCont B' H (d.ampLp V i) t (φ ω) := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [rowCont_finite hB H (rowY i),
      transportedRow_cont hB hB' hφ hle hBs hmod H (rowX i),
      hφ.quasiMeasurePreserving.ae (rowCont_finite hB' H (rowX i))] with ω h₁ h₂ h₃ t
    change itoVecCont B H (rowY i) t ω = itoVecCont B' H (rowX i) t (φ ω)
    rw [← h₁ t, hrow, h₂ t, h₃ t]
  filter_upwards [hdrift, hito, hφ.quasiMeasurePreserving.ae hXe] with ω hD hM hω t
  have he : (fun r ↦ c.freePath B (x₀ ∘ φ) Y r ω) =
      fun r ↦ d.freePath B' x₀ V r (φ ω) := by
    funext r
    unfold LipschitzCoeff.freePath
    rw [hD r, show (fun i ↦ itoVecCont B H (c.ampLp Y i) r ω) = _ from funext fun i ↦ hM i r]
    rfl
  change X t (φ ω) = reflectPath reflect H (fun r ↦ c.freePath B (x₀ ∘ φ) Y r ω) t
  rw [he]
  exact hω t

end Transport

section Original

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] {m N n p q k : ℕ}
  {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ F B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
  (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)
  (inp : InputFamily N) (H ρ U R : ℝ≥0) (w : Fin k → Fin N) (θ : Par N n p q k)

include hB hnull in
/-- The canonical version agrees with the flow on the actual Brownian ground. -/
theorem driverFlow_original
    {G : WienerBank m → C(Par N n p q k, C(HorizonTime (H : ℝ), St N n p q))}
    (hG : (fun ω : Canon (driverLaw m) ↦ G (toPrim (driverLaw m) ω).2 θ) =ᵐ[
        (driverLaw m).completion]
      pathOn H (flowSol I hI inp H ρ U R (driver_brownian m) (canon_null _) w θ)
        (flowSol_spec I hI inp H ρ U R (driver_brownian m) (canon_null _) w θ).1) :
    (fun ω ↦ G (originalDrivers μ B ω) θ) =ᵐ[μ]
      pathOn H (flowSol I hI inp H ρ U R hB hnull w θ)
        (flowSol_spec I hI inp H ρ U R hB hnull w θ).1 := by
  let hφ := measurePreserving_toDriver hB hnull
  let hcan := driver_brownian m
  let hcn := canon_null (driverLaw m)
  let C := flowCoeff (ℱ := F) I hI inp H ρ U R w θ
  let φ := toDriver μ B
  have hV : C.IsSolution (μ := μ) (T := H) B (PathReflection.floor mindFloor) (flowStart R θ)
      (fun t ↦ flowSol I hI inp H ρ U R hcan hcn w θ t ∘ φ) :=
    solution_transport hB hcan hφ (comap_driver_le hB hnull) (sourceVersion_brownian hB hnull)
      (fun j t ↦ (sourceVersion_ae hB).mono fun _ h ↦ h j t) H C
      (flowCoeff I hI inp H ρ U R w θ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (.floor mindFloor) (flowSol_spec I hI inp H ρ U R hcan hcn w θ)
  obtain ⟨V, -, hUniq⟩ := C.exists_unique_solution (T := H) hB (.floor mindFloor) hnull
    (show StronglyMeasurable[F 0] (flowStart R θ) from stronglyMeasurable_const) (memLp_const _)
  filter_upwards [hφ.quasiMeasurePreserving.ae hG, hUniq _ hV,
    hUniq _ (flowSol_spec I hI inp H ρ U R hB hnull w θ)] with ω h₁ h₂ h₃
  have h₁' : G (originalDrivers μ B ω) θ =
      pathOn H (flowSol I hI inp H ρ U R hcan hcn w θ) _ (φ ω) := h₁
  rw [h₁']
  apply ContinuousMap.ext
  intro t
  exact (h₂ ((t : ℝ).toNNReal)).trans (h₃ ((t : ℝ).toNNReal)).symm

end Original
end
end MindFormal.A1553NativeStopping
