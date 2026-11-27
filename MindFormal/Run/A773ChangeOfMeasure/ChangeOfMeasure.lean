import MindFormal.Run.A773ChangeOfMeasure.BoxTrade
import MindFormal.Run.A695LearningValue.ProgressivePulse
import MindFormal.Run.A695LearningValue.NativeSourceBinding
import MindFormal.Run.A617Choice.WorldPrefix
import MindFormal.Tools.A695LearningValue.ProgressiveChangePrice
import MindFormal.Tools.A773ChangeOfMeasure.Stopped

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G05: CC1.5's localized change of measure.

Takes: a complete constant-loading native run `S` of EQUATIONS' mind on its
original finite Brownian ground (`hB`), with one source per noisy scalar
coordinate and the constant invertible joint loading `L` of every noisy
coordinate (relations, activities, all value components; the D4 traces carry
no noise); a deterministic start `s₀`; a declared action-independent
presentation `u` (the world's input is `u` at every time, whatever the
history), measurable, nonnegative and bounded on the deadline's interval;
the activity floor at zero only (the run's construction); a deadline `H`.

Provides (proved): CC1.4's auxiliary run `S.aux` on the same ground, the
same start, presentation, native reads and pauses, with the auxiliary
coefficients (`auxData`: activity decays at `ν`, D4 unchanged, no relation or
value drift); its first exit `boxExit S R` from the open box of radius `R`,
a stopping time; CC1.5's control stopped at that exit (`cutControl`, the
added drift read through `L⁻¹`, bounded and progressive), and its
exponential density `boundedLikelihood hB H (cutDrift …)`
`= exp(∫₀^H V·dZ - ½∫₀^H ‖V‖²)` with `V` that stopped control, i.e.
`exp(∫₀^{H∧t_R} Σ⁻¹𝔟^add·dZ - ½∫₀^{H∧t_R} ‖Σ⁻¹𝔟^add‖²)`.

`cc15_box`: for every measurable event `D` of the full state path on `[0,H]`,
the chance that the actual run has `D` and stays in the box through `H`
equals the integral of that density over the auxiliary run's `D` and box
event. `cc15`: as `R → ∞` these integrals converge to the chance of `D`.

Instantiation: supply the native run's primitive data with its driver
identified as `L` of the ground's sources, its start and presentation. -/

namespace MindFormal.A773ChangeOfMeasure
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology AccessibleOutcome A695LearningValue
  A617Settling DeterministicBrownianShift.Joint ItoFiltration A595Carried
attribute [local instance] Classical.decEq
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) (Noisy N n T)}

/-- CC1.4's auxiliary run: the same ground, sources, start, world, native
reads and pauses, with the auxiliary coefficients. -/
def auxRun (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩) :
    PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩 :=
  { S with
    data := auxData S.data
    regular := auxData_regular S.regular
    rate_nonneg := S.rate_nonneg }

/-- The first time the auxiliary run's full state reaches norm `R`. -/
def boxExit (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩) (R : ℝ≥0) :
    Ω → WithTop ℝ≥0 :=
  levelHit (fun t ω ↦ ‖(((auxRun S).globalData ω).path t).val‖) R

theorem boxExit_stopping (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩) (R : ℝ≥0) :
    IsStoppingTime S.filtration (boxExit S R) := by
  refine isStoppingTime_levelHit (fun t ↦ ?_) (fun ω ↦ continuous_norm.comp
    (continuous_subtype_val.comp ((auxRun S).globalData ω).path.continuous)) R
  have h := (physicalBrownian_adapted_stopping (auxRun S)).1 t
  exact (continuous_norm.measurable.comp
    (continuous_subtype_val.measurable.comp h)).stronglyMeasurable

theorem boxExit_le_iff (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩) (R : ℝ≥0)
    (ω : Ω) (s : ℝ≥0) :
    boxExit S R ω ≤ s ↔ ∃ t ≤ s, (R : ℝ) ≤ ‖(((auxRun S).globalData ω).path t).val‖ :=
  levelHit_le_iff (X := fun t ω ↦ ‖(((auxRun S).globalData ω).path t).val‖)
    (continuous_norm.comp (continuous_subtype_val.comp ((auxRun S).globalData ω).path.continuous))
    R s

/-- CC1.5's control `Σ⁻¹ 𝔟^add` along the auxiliary run, stopped at its box exit. -/
def cutControl (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) : Noisy N n T → ℝ :=
  if (t : WithTop ℝ≥0) ≤ boxExit S R ω then
    globalAddControl ((auxRun S).globalData ω) S.data L U R u t else 0

theorem addControl_along_progressive (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    {u : ℝ≥0 → Fin N → ℝ} (hu : Measurable u) :
    Progressive S.filtration
      (fun t ω ↦ globalAddControl ((auxRun S).globalData ω) S.data L U R u t) :=
  addControl_progressive S.filtration S.data S.regular L U R u hu
    (fun t ω ↦ ((auxRun S).globalData ω).pulse t)
    (fun t ω ↦ (((auxRun S).globalData ω).path t).val)
    (physical_pulse_progressive (auxRun S)) (physical_state_progressive (auxRun S))

theorem cutControl_progressive (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    {u : ℝ≥0 → Fin N → ℝ} (hu : Measurable u) :
    Progressive S.filtration (cutControl S L U R u) :=
  progressive_stopped (boxExit_stopping S R) (addControl_along_progressive S L U R hu)

theorem cutControl_bound (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖cutControl S L U R u t ω‖ ≤ addControlBound S.data S.regular L U R := by
  unfold cutControl
  split_ifs
  · exact addControlBound_spec _ _ _ _ _ _ _ _
  · simp

/-- The stopped control as a predictable square-integrable integrand on `[0,H]`. -/
def cutDrift (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩) [IsProbabilityMeasure S.μ]
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    {u : ℝ≥0 → Fin N → ℝ} (hu : Measurable u) (H : ℝ≥0) :
    Noisy N n T → Lp ℝ 2 (predMeasure S.filtration S.μ H) :=
  progressiveLp (μ := S.μ) (cutControl_progressive S L U R hu)
    (addControlBound S.data S.regular L U R) (cutControl_bound S L U R u) H

/-- The declared presentation, frozen after the deadline so that it is bounded. -/
def presentProgram (u : ℝ≥0 → Fin N → ℝ) (hu : Measurable u) (hnn : ∀ t, 0 ≤ u t)
    (H U : ℝ≥0) (hU : ∀ t ≤ H, ‖u t‖ ≤ U) : InputProgram N where
  read p := u (min p.1.toNNReal H)
  measurable := hu.comp ((measurable_real_toNNReal.comp measurable_fst).min measurable_const)
  bound := U
  bound_nonneg := U.coe_nonneg
  bounded _p := hU _ (min_le_right _ _)
  nonnegative _p := hnn _

/-- The original mind as a native path map of its compact sources. -/
def presentSystem (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (s₀ : PhysicalState N n T Λ)
    (u : ℝ≥0 → Fin N → ℝ) (hu : Measurable u) (hnn : ∀ t, 0 ≤ u t)
    (H U : ℝ≥0) (hU : ∀ t ≤ H, ‖u t‖ ≤ U) : FinitePathSystem N n T Λ (Noisy N n T) where
  data := S.data
  regular := S.regular
  rate_nonneg := S.rate_nonneg
  start := s₀
  program := presentProgram u hu hnn H U hU
  pause := S.pause
  pause_pos := S.pause_pos
  reads := S.reads
  matrix c j := fullLoading (Λ := Λ) L (Pi.single j 1) c
  trace_zero _i _l _j := rfl

theorem presentSystem_load (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (s₀ : PhysicalState N n T Λ)
    (u : ℝ≥0 → Fin N → ℝ) (hu : Measurable u) (hnn : ∀ t, 0 ≤ u t)
    (H U : ℝ≥0) (hU : ∀ t ≤ H, ‖u t‖ ≤ U) (z : Noisy N n T → ℝ)
    (c : CoordinateIndex (Fin N) n T Λ) :
    (∑ j, (presentSystem S L s₀ u hu hnn H U hU).matrix c j * z j) =
      fullLoading (Λ := Λ) L z c := by
  have hz : z = ∑ j, z j • (Pi.single j (1 : ℝ) : Noisy N n T → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single z]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  conv_rhs => rw [hz]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fullLoading (Λ := Λ) L (Pi.single j 1) c * z j = _
  ring

/-- The actual run on `[0,H]` is the original mind's native path map of the
ground's compact sources. -/
theorem actual_binding (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩)
    {B : Noisy N n T → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration S.μ S.filtration B)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (s₀ : PhysicalState N n T Λ)
    (hs₀ : ∀ ω, S.start ω = s₀)
    (u : ℝ≥0 → Fin N → ℝ) (hu : Measurable u) (hnn : ∀ t, 0 ≤ u t)
    (hv : ∀ᵐ ω ∂S.μ, ∀ (t : ℝ≥0) h, (S.globalData ω).read t h = u t)
    (hdriver : ∀ᵐ ω ∂S.μ, ∀ t, (S.globalData ω).driver t = fullLoading L (fun j ↦ B j t ω))
    (H U : ℝ≥0) (hU : ∀ t ≤ H, ‖u t‖ ≤ U) :
    ∀ᵐ ω ∂S.μ, nativeCompactPath (S.globalData ω) H =
      physicalPathValue ((presentSystem S L s₀ u hu hnn H U hU).path H (sourcePaths hB H ω)) := by
  set F := presentSystem S L s₀ u hu hnn H U hU
  have hm : ∀ᵐ ω ∂S.μ, ∀ j t, continuousSource hB j t ω = B j t ω :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).mk_ae_forall_eq
  have hz : ∀ᵐ ω ∂S.μ, ∀ j, B j 0 ω = 0 :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).eval_zero_ae_eq_zero
  filter_upwards [hv, hdriver, hm, hz] with ω hw hdr hm hz
  have he : ({ F.finite H (sourcePaths hB H ω) with
      world := ((S.globalData ω).toFinite H).world } : PhysicalCouplingData (H : ℝ) N n T Λ) =
      (S.globalData ω).toFinite H := by
    apply physical_coupling_ext
    · rfl
    · exact (hs₀ ω).symm
    · ext t c
      change ∑ j, F.matrix c j * (continuousSource hB j ⟨t, t.property.1⟩ ω -
        continuousSource hB j 0 ω) = (S.globalData ω).driver ⟨t, t.property.1⟩ c
      simp only [hm, hz, sub_zero]
      rw [hdr, presentSystem_load]
    · rfl
    · rfl
    · rfl
    · rfl
  have hread : ∀ t ∈ Ico (0 : ℝ) H, ∀ h,
      (F.finite H (sourcePaths hB H ω)).world.read t h =
        ((S.globalData ω).toFinite H).world.read t h := by
    intro t ht h
    change u (min t.toNNReal H) = (S.globalData ω).read t h
    have htH : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2.le
    rw [min_eq_left htH, ← hw t.toNNReal h, Real.coe_toNNReal t ht.1]
  have hb := (A617Choice.coupled_world_before (F.finite H (sourcePaths hB H ω))
    ((S.globalData ω).toFinite H).world hread).1
  rw [he] at hb
  exact congrArg physicalPathValue hb

/-- G05 at one box: the chance that the actual run has the path event `D`
on `[0,H]` and stays in the open box of radius `R` through `H` is the
integral of CC1.5's stopped exponential density over the auxiliary run's
event `D` and box event. -/
theorem cc15_box (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩) [IsProbabilityMeasure S.μ]
    {B : Noisy N n T → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration S.μ S.filtration B)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (s₀ : PhysicalState N n T Λ)
    (hs₀ : ∀ ω, S.start ω = s₀)
    (u : ℝ≥0 → Fin N → ℝ) (hu : Measurable u) (hnn : ∀ t, 0 ≤ u t)
    (hv : ∀ᵐ ω ∂S.μ, ∀ (t : ℝ≥0) h, (S.globalData ω).read t h = u t)
    (hdriver : ∀ᵐ ω ∂S.μ, ∀ t, (S.globalData ω).driver t = fullLoading L (fun j ↦ B j t ω))
    (H U : ℝ≥0) (hU : ∀ t ≤ H, ‖u t‖ ≤ U) (R : ℝ≥0)
    {D : Set C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ)} (hD : MeasurableSet D) :
    S.μ {ω | nativeCompactPath (S.globalData ω) H ∈ D ∧
        ‖nativeCompactPath (S.globalData ω) H‖ < R} =
      ∫⁻ ω in {ω | nativeCompactPath ((auxRun S).globalData ω) H ∈ D ∧
          ‖nativeCompactPath ((auxRun S).globalData ω) H‖ < R},
        ENNReal.ofReal (boundedLikelihood hB H (cutDrift S L U R hu H) ω) ∂S.μ := by
  classical
  set K := addControlBound S.data S.regular L U R
  have hc := cutControl_progressive S L U R hu
  set f := progressiveLp (μ := S.μ) hc K (cutControl_bound S L U R u) H with hfdef
  have hf := progressiveLp_bound (μ := S.μ) hc K (cutControl_bound S L U R u) H
  set Q := boundedTilt hB H f
  have hQμ := boundedTilt_equivalent hB H f
  set W := boundedCorrectedPaths hB H f K K.coe_nonneg
  have hlaw := bounded_corrected_paths_law hB H f K K.coe_nonneg hf
  have hWid : ∀ᵐ ω ∂S.μ, ∀ j (t : Icc (0 : ℝ≥0) H), W ω j t = B j t ω -
      ∫ s in Ioc 0 (t : ℝ≥0), cutControl S L U R u s ω j ∂timeMeasure := by
    filter_upwards [boundedCorrectedSource_version hB H f K hf,
      progressiveLp_drift (μ := S.μ) hc K (cutControl_bound S L U R u) H] with ω hw hd j t
    change boundedCorrectedSource hB H f K j t ω = _
    rw [hw, correctedBrownian, hd j t, min_eq_left t.property.2]
  set F := presentSystem S L s₀ u hu hnn H U hU
  have hbind := actual_binding S hB L s₀ hs₀ u hu hnn hv hdriver H U hU
  -- the event as a set of compact sources
  set Φ : Set (CompactSources H (Noisy N n T)) :=
    {w | physicalPathValue (F.path H w) ∈ D ∧ ‖physicalPathValue (F.path H w)‖ < R}
  have hPV : Measurable (fun x : C(HorizonTime (H : ℝ), PhysicalState N n T Λ) ↦
      physicalPathValue x) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact continuous_subtype_val.measurable.comp (ContinuousMap.measurable_eval t)
  have hΦ : MeasurableSet Φ := by
    have hm := hPV.comp (F.measurable H)
    exact (hm hD).inter (measurableSet_lt (continuous_norm.measurable.comp hm) measurable_const)
  have hYm := nativeCompactPath_measurable (auxRun S) H
  have hXm := nativeCompactPath_measurable S H
  set Y := fun ω ↦ nativeCompactPath ((auxRun S).globalData ω) H
  have hYset : MeasurableSet {ω | Y ω ∈ D ∧ ‖Y ω‖ < R} :=
    (hYm hD).inter (measurableSet_lt (continuous_norm.measurable.comp hYm) measurable_const)
  -- step 1: the actual event is the source event
  have h1 : S.μ {ω | nativeCompactPath (S.globalData ω) H ∈ D ∧
      ‖nativeCompactPath (S.globalData ω) H‖ < R} = S.μ (sourcePaths hB H ⁻¹' Φ) := by
    apply measure_congr
    filter_upwards [hbind] with ω hω
    change (nativeCompactPath (S.globalData ω) H ∈ D ∧
      ‖nativeCompactPath (S.globalData ω) H‖ < R) = (sourcePaths hB H ω ∈ Φ)
    rw [hω]
    rfl
  -- step 2: corrected sources have the original law under the tilt
  have h2 : S.μ (sourcePaths hB H ⁻¹' Φ) = Q (W ⁻¹' Φ) := (hlaw.measure_mem_eq hΦ).symm
  -- step 3: pathwise, the corrected event is the auxiliary event
  have hpath : ∀ᵐ ω ∂S.μ, (W ω ∈ Φ) = (Y ω ∈ D ∧ ‖Y ω‖ < R) := by
    have hz : ∀ᵐ ω ∂S.μ, ∀ j, B j 0 ω = 0 :=
      ae_all_iff.mpr fun j ↦ (hB.brownian j).eval_zero_ae_eq_zero
    filter_upwards [hv, hdriver, hWid, hz] with ω hvω hdr hWω hzω
    apply propext
    refine box_event_trade ((auxRun S).globalData ω) F H L U R u rfl (hs₀ ω) rfl rfl
      (fun t ht h ↦ ?_) (fun t _ h ↦ hvω t h) hU
      (presentSystem_load S L s₀ u hu hnn H U hU) (fun j t ↦ B j t ω) hzω
      (fun t _ ↦ hdr t) (boxExit S R ω) (boxExit_le_iff S R ω) (W ω) (fun j t ↦ ?_) ?_ D
    · change u (min ((t : ℝ≥0) : ℝ).toNNReal H) = u t
      rw [Real.toNNReal_coe, min_eq_left ht]
    · rw [hWω j t]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [cutControl]
      split_ifs <;> rfl
    · exact progressive_real_integrable (addControl_along_progressive S L U R hu) K
        (fun t ω ↦ addControlBound_spec _ _ _ _ _ _ _ _) H ω
  have h3 : Q (W ⁻¹' Φ) = Q {ω | Y ω ∈ D ∧ ‖Y ω‖ < R} :=
    measure_congr (hQμ.1.ae_le (by
      filter_upwards [hpath] with ω hω
      exact hω))
  -- step 4: the tilt is the density
  rw [h1, h2, h3]
  exact withDensity_apply _ hYset

/-- G05: CC1.5. For every measurable event `D` of the actual full state path on
`[0,H]`, its chance is the limit, over boxes of radius `R → ∞`, of the
integral of CC1.5's stopped exponential density over the auxiliary run's event
`D` and box event. -/
theorem cc15 (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩) [IsProbabilityMeasure S.μ]
    {B : Noisy N n T → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration S.μ S.filtration B)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (s₀ : PhysicalState N n T Λ)
    (hs₀ : ∀ ω, S.start ω = s₀)
    (u : ℝ≥0 → Fin N → ℝ) (hu : Measurable u) (hnn : ∀ t, 0 ≤ u t)
    (hv : ∀ᵐ ω ∂S.μ, ∀ (t : ℝ≥0) h, (S.globalData ω).read t h = u t)
    (hdriver : ∀ᵐ ω ∂S.μ, ∀ t, (S.globalData ω).driver t = fullLoading L (fun j ↦ B j t ω))
    (H U : ℝ≥0) (hU : ∀ t ≤ H, ‖u t‖ ≤ U)
    {D : Set C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ)} (hD : MeasurableSet D) :
    Tendsto (fun R : ℕ ↦ ∫⁻ ω in {ω | nativeCompactPath ((auxRun S).globalData ω) H ∈ D ∧
          ‖nativeCompactPath ((auxRun S).globalData ω) H‖ < (R : ℝ≥0)},
        ENNReal.ofReal (boundedLikelihood hB H (cutDrift S L U (R : ℝ≥0) hu H) ω) ∂S.μ)
      atTop (𝓝 (S.μ {ω | nativeCompactPath (S.globalData ω) H ∈ D})) := by
  have heq : ∀ R : ℕ, S.μ {ω | nativeCompactPath (S.globalData ω) H ∈ D ∧
      ‖nativeCompactPath (S.globalData ω) H‖ < ((R : ℝ≥0) : ℝ)} = _ :=
    fun R ↦ cc15_box S hB L s₀ hs₀ u hu hnn hv hdriver H U hU (R : ℝ≥0) hD
  simp_rw [← heq]
  have hmono : Monotone (fun R : ℕ ↦ {ω | nativeCompactPath (S.globalData ω) H ∈ D ∧
      ‖nativeCompactPath (S.globalData ω) H‖ < ((R : ℝ≥0) : ℝ)}) := by
    intro R R' hR ω hω
    refine ⟨hω.1, lt_of_lt_of_le hω.2 ?_⟩
    exact_mod_cast hR
  have hunion : (⋃ R : ℕ, {ω | nativeCompactPath (S.globalData ω) H ∈ D ∧
      ‖nativeCompactPath (S.globalData ω) H‖ < ((R : ℝ≥0) : ℝ)}) =
      {ω | nativeCompactPath (S.globalData ω) H ∈ D} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨R, hR, -⟩
      exact hR
    · intro hω
      obtain ⟨R, hR⟩ := exists_nat_gt ‖nativeCompactPath (S.globalData ω) H‖
      exact ⟨R, hω, by exact_mod_cast hR⟩
  rw [← hunion]
  exact tendsto_measure_iUnion_atTop hmono

end
end MindFormal.A773ChangeOfMeasure
