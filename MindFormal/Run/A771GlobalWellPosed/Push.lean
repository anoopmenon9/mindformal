import MindFormal.Run.A771GlobalWellPosed.Construction
set_option linter.style.header false

/-!
02.12, G01: **the floor's push and the timed records of a run.** At a level, a run's free path is
the start plus the drift integral plus the integral of the mind's own amplitude along it
(`levelFree`); its push is the run minus the free path (`levelPush`). Up to the level's horizon
and the run's own exit, the push is zero on every relation, value and trace coordinate, and on
each activity it is the running maximum of the free path's negative part (`floorRegulator`):
continuous, nondecreasing, zero at the start, and constant on any interval on which the activity
stays positive (`push_spec`). Two runs that agree on a path have the same records, free paths and
pushes there (`levelPush_congr`).
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open MindFormal.StateMindData MindFormal.ItoFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] {M : StateMindData Ω N n T Λ J}
  {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
  (hXa : StronglyAdapted M.filtration X)

/-- 02.12: a process's free path at a bridge: its start plus the drift integral plus the integral
against the sources of the mind's own coefficients read along it, at its clamped state. -/
def levelFree (x₀ : Ω → MindState (Fin N) n T Λ) (t : ℝ≥0) (ω : Ω) : MindState (Fin N) n T Λ :=
  ((ownCoeff M hX hXa).truncate M.radius).freePath M.sources x₀ (clampLp hX hXa) t ω

/-- 02.12: **the floor's push of a process at a bridge**: the process minus its free path. -/
def levelPush (x₀ : Ω → MindState (Fin N) n T Λ) (t : ℝ≥0) (ω : Ω) : MindState (Fin N) n T Λ :=
  X t ω - levelFree hX hXa x₀ t ω

/-- 02.12: **the floor's push at a bridge, at the activity floor**: almost surely the free path is
continuous, and at every time within the horizon up to the process's own exit the push is zero on
every coordinate other than an activity and, on each activity, the running maximum of the free
path's negative part (`floorRegulator`); that maximum is continuous, nondecreasing, zero at the
start, and constant on any interval on which the reflected activity stays positive. -/
def FloorPush (x₀ : Ω → MindState (Fin N) n T Λ) : Prop :=
  ∀ᵐ ω ∂M.μ, ∃ hF : Continuous fun t ↦ levelFree hX hXa x₀ t ω,
    (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ownExit M hX ω → t ≤ M.horizon →
      (∀ c, mindFloor c = false → levelPush hX hXa x₀ t ω c = 0) ∧
      ∀ i, levelPush hX hXa x₀ t ω (.inr (.inl i)) =
        floorRegulator (pathCoordinate (toHorizon M.horizon _ hF) (.inr (.inl i)))
          (horizonPoint M.horizon t)) ∧
    ∀ i, Continuous (floorRegulator (pathCoordinate (toHorizon M.horizon _ hF) (.inr (.inl i))))
      ∧ Monotone (floorRegulator (pathCoordinate (toHorizon M.horizon _ hF) (.inr (.inl i))))
      ∧ floorRegulator (pathCoordinate (toHorizon M.horizon _ hF) (.inr (.inl i)))
          ⟨0, le_rfl, M.horizon.coe_nonneg⟩ = 0
      ∧ ∀ a b : HorizonTime (M.horizon : ℝ), a ≤ b →
        (∀ u ∈ Icc a b, 0 < floorReflection
          (pathCoordinate (toHorizon M.horizon _ hF) (.inr (.inl i))) u) →
        floorRegulator (pathCoordinate (toHorizon M.horizon _ hF) (.inr (.inl i))) a =
          floorRegulator (pathCoordinate (toHorizon M.horizon _ hF) (.inr (.inl i))) b

include hXa in
/-- **The floor's push of a solution**: a process solving the equation from a physical start has
the floor's push of `FloorPush`. -/
theorem push_spec (hM : M.ranges = floorRanges) {x₀ : Ω → MindState (Fin N) n T Λ}
    (hx₀ : ∀ ω, PhysicalMindState (x₀ ω)) (hsol : SolvesOwn hX hXa x₀) :
    FloorPush hX hXa x₀ := by
  filter_upwards [hsol.2, ((ownCoeff M hX hXa).truncate M.radius).continuous_freePath
    (μ := M.μ) (T := M.horizon) M.brownian x₀ (clampLp hX hXa)] with ω heq hF
  refine ⟨hF, fun t ht htH ↦ ?_, fun i ↦ ⟨floorRegulator_continuous _,
    floorRegulator_monotone _, ?_, fun a b hab hpos ↦ floorRegulator_flat _ a b hab hpos⟩⟩
  · have hX' := heq t ht htH
    have hrefl : X t ω = productReflection mindFloor (toHorizon M.horizon _ hF)
        (horizonPoint M.horizon t) := by
      rw [hX']
      change reflectPath M.ranges.pathReflection M.horizon _ t = _
      rw [hM, floorRanges_pathReflection, reflectPath_of_continuous _ _ hF]
      rfl
    have hpt : toHorizon M.horizon _ hF (horizonPoint M.horizon t) = levelFree hX hXa x₀ t ω := by
      rw [toHorizon_horizonPoint, min_eq_left htH]
      rfl
    refine ⟨fun c hc ↦ ?_, fun i ↦ ?_⟩
    · change X t ω c - levelFree hX hXa x₀ t ω c = 0
      rw [hrefl, (productReflection_coordinates mindFloor _ _ c).2 hc, ← hpt]
      exact sub_self _
    · change X t ω (.inr (.inl i)) - levelFree hX hXa x₀ t ω (.inr (.inl i)) = _
      rw [hrefl, ← hpt]
      change floorReflection (pathCoordinate (toHorizon M.horizon _ hF) (.inr (.inl i))) _ -
        (toHorizon M.horizon _ hF) (horizonPoint M.horizon t) (.inr (.inl i)) = _
      change ((toHorizon M.horizon _ hF) (horizonPoint M.horizon t) (.inr (.inl i)) +
        floorRegulator _ _) - _ = _
      rw [add_sub_cancel_left]
      rfl
  · refine (floorReflection_initial M.horizon.coe_nonneg _ ?_).1
    change 0 ≤ levelFree hX hXa x₀ (Real.toNNReal 0) ω (.inr (.inl i))
    simp only [Real.toNNReal_zero, levelFree, LipschitzCoeff.freePath, driftPath,
      min_eq_left zero_le, Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero,
      (itoVecCont_spec M.brownian M.horizon _).2.1]
    change 0 ≤ x₀ ω (.inr (.inl i)) + 0
    rw [add_zero]
    exact (hx₀ ω).1 i

variable {Y : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hY : ∀ ω, Continuous fun t ↦ Y t ω)
  (hYa : StronglyAdapted M.filtration Y)

include hXa hYa in
/-- **Agreeing processes have the same free paths and pushes**: almost surely, on every path on
which two processes agree up to the horizon. -/
theorem levelPush_congr (x₀ : Ω → MindState (Fin N) n T Λ) :
    ∀ᵐ ω ∂M.μ, (∀ t ≤ M.horizon, X t ω = Y t ω) → ∀ t ≤ M.horizon,
      levelFree hX hXa x₀ t ω = levelFree hY hYa x₀ t ω ∧
        levelPush hX hXa x₀ t ω = levelPush hY hYa x₀ t ω := by
  have hc : ∀ ω ∈ {ω | ∀ t ≤ M.horizon, X t ω = Y t ω}, ∀ s x,
      ((ownCoeff M hX hXa).truncate M.radius).drift (s, ω) x =
          ((ownCoeff M hY hYa).truncate M.radius).drift (s, ω) x ∧
        ((ownCoeff M hX hXa).truncate M.radius).amp (s, ω) x =
          ((ownCoeff M hY hYa).truncate M.radius).amp (s, ω) x := by
    intro ω hω s x
    have hp := pieceArgs_congr (M := M) (θ := fun _ ↦ (0 : WithTop ℝ≥0))
      (θ' := fun _ ↦ (0 : WithTop ℝ≥0)) rfl (ownRecs_congr hX hY hω) s
      (clampBox M.radius x)
    exact ⟨congrArg M.driftMap hp, congrArg M.amp hp⟩
  have hcl : ∀ᵐ ω ∂M.μ, ω ∈ {ω | ∀ t ≤ M.horizon, X t ω = Y t ω} →
      ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 M.horizon)),
        (clampLp hX hXa) (s, ω) = (clampLp hY hYa) (s, ω) := by
    have h1 := ae_section_eq_of_ae_eq (μ := M.μ) (T := M.horizon) (Lp.stronglyMeasurable _)
      (StronglyAdapted.isStronglyPredictable_of_leftContinuous (adapted_clampCandidate M.radius hXa)
        (fun ω _ ↦ (continuous_clampCandidate M.radius hX ω).continuousWithinAt))
      (memLp_clampCandidate (μ := M.μ) (T := M.horizon) M.radius hX hXa).coeFn_toLp
    have h2 := ae_section_eq_of_ae_eq (μ := M.μ) (T := M.horizon) (Lp.stronglyMeasurable _)
      (StronglyAdapted.isStronglyPredictable_of_leftContinuous (adapted_clampCandidate M.radius hYa)
        (fun ω _ ↦ (continuous_clampCandidate M.radius hY ω).continuousWithinAt))
      (memLp_clampCandidate (μ := M.μ) (T := M.horizon) M.radius hY hYa).coeFn_toLp
    filter_upwards [h1, h2] with ω h1 h2 hωA
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with s hs1 hs2 hsI
    rw [clampLp, clampLp, hs1, hs2]
    change clampBox M.radius (X s ω) = clampBox M.radius (Y s ω)
    rw [hωA s hsI.2]
  -- the free paths at the two coefficients agree on those paths
  have hrep : ∀ (d : LipschitzCoeff M.filtration (CoordinateIndex (Fin N) n T Λ) J)
      (Z : Lp (CoordinateIndex (Fin N) n T Λ → ℝ) 2 (predMeasure M.filtration M.μ M.horizon)) i k,
      ∀ᵐ ω ∂M.μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 M.horizon)),
        d.ampLp Z i k (s, ω) = d.amp (s, ω) (Z (s, ω)) i k :=
    fun d Z i k ↦ ae_section_eq_of_ae_eq (Lp.stronglyMeasurable _)
      (d.stronglyMeasurable_amp (Lp.stronglyMeasurable Z).measurable i k) (d.coeFn_ampLp Z i k)
  have hito : ∀ i, ∀ᵐ ω ∂M.μ, ω ∈ {ω | ∀ t ≤ M.horizon, X t ω = Y t ω} → ∀ s,
      itoVecCont M.sources M.horizon
          (((ownCoeff M hX hXa).truncate M.radius).ampLp (clampLp hX hXa) i) s ω =
        itoVecCont M.sources M.horizon
          (((ownCoeff M hY hYa).truncate M.radius).ampLp (clampLp hY hYa) i) s ω := by
    intro i
    filter_upwards [itoVecCont_eq_of_ae_eq M.brownian
        (((ownCoeff M hX hXa).truncate M.radius).ampLp (clampLp hX hXa) i)
        (((ownCoeff M hY hYa).truncate M.radius).ampLp (clampLp hY hYa) i), hcl,
      ae_all_iff.mpr fun k ↦ hrep _ (clampLp hX hXa) i k,
      ae_all_iff.mpr fun k ↦ hrep _ (clampLp hY hYa) i k] with ω hω h12 h1 h2 hA s
    have hT := hω M.horizon le_rfl (by
      have h1' := ae_all_iff.mpr h1
      have h2' := ae_all_iff.mpr h2
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (h12 hA),
        (ae_restrict_iff' measurableSet_Ioc).mp h1', (ae_restrict_iff' measurableSet_Ioc).mp h2']
        with u hu hu1 hu2 huI k
      rw [hu1 huI k, hu2 huI k, hu huI, (hc ω hA u _).2])
    rw [← itoVecCont_min, ← itoVecCont_min (u := s)]
    exact hT (min s M.horizon) (min_le_right s M.horizon)
  filter_upwards [hcl, ae_all_iff.mpr hito] with ω h12 hi hA t ht
  have hdrift : driftPath (fun z ↦ ((ownCoeff M hX hXa).truncate M.radius).drift z
        ((clampLp hX hXa) z)) M.horizon t ω =
      driftPath (fun z ↦ ((ownCoeff M hY hYa).truncate M.radius).drift z
        ((clampLp hY hYa) z)) M.horizon t ω := by
    unfold driftPath
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (h12 hA)] with s hs hsI
    rw [hs ⟨hsI.1, hsI.2.trans (min_le_right t M.horizon)⟩, (hc ω hA s _).1]
  have hito' : (fun i ↦ itoVecCont M.sources M.horizon
      (((ownCoeff M hX hXa).truncate M.radius).ampLp (clampLp hX hXa) i) t ω) =
      fun i ↦ itoVecCont M.sources M.horizon
        (((ownCoeff M hY hYa).truncate M.radius).ampLp (clampLp hY hYa) i) t ω :=
    funext fun i ↦ hi i hA t
  have hfree : levelFree hX hXa x₀ t ω = levelFree hY hYa x₀ t ω := by
    simp only [levelFree, LipschitzCoeff.freePath, hdrift, hito']
  exact ⟨hfree, by simp only [levelPush, hA t ht, hfree]⟩

end
end MindFormal.A771GlobalWellPosed
