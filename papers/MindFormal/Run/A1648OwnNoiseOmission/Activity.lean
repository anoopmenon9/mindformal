/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A674GeneralNoise.Continuation
import MindFormal.Run.CountableScopeRepair.CompleteProjection
import MindFormal.Run.A1625LongOmission.Activity

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1648OwnNoiseOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open CountableScopeRepair.CompleteProjection (coordinateInnovation window_innovation)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- A single complete mind with its original source family and filtration. -/
abbrev NativeRun (hB : BrownianFiltration μ ℱ B) :=
  CompleteExperiment (A := Unit) (N := fun _ ↦ N) (n := fun _ ↦ n)
    (V := fun _ ↦ T) (Λ := fun _ ↦ Λ) hB

variable (E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB)

abbrev member : EquationInstance N n T Λ J := E.observed.member ()

def act (i : Fin N) (t : ℝ≥0) (ω : Ω) : ℝ :=
  GivenCompleteHistory.activity E.observed () t ω i

def actTarget (i : Fin N) (t : ℝ≥0) (ω : Ω) : ℝ :=
  GivenCompleteHistory.target E.observed () t ω i

def actDrift (i : Fin N) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (member E).drift.activity.ν * (actTarget E i t ω - act E i t ω)

theorem actTarget_bounds (i : Fin N) (t : ℝ≥0) (ω : Ω) :
    0 ≤ actTarget E i t ω ∧ actTarget E i t ω < 1 - (member E).drift.activity.g :=
  assembledTarget_bounds (member E).drift (E.observed.input t ω ())
    (E.observed.rawMode t ω ()) (E.observed.path () t ω) i

theorem act_continuous (i : Fin N) (ω : Ω) : Continuous fun t ↦ act E i t ω :=
  GivenCompleteHistory.activity_continuous E.observed () ω i

theorem act_adapted (i : Fin N) : StronglyAdapted ℱ (act E i) :=
  GivenCompleteHistory.activity_adapted E.observed () i

theorem act_measurable (i : Fin N) (t : ℝ≥0) : Measurable (act E i t) :=
  ((act_adapted E i t).mono (ℱ.le t)).measurable

theorem act_predictable (i : Fin N) : IsStronglyPredictable ℱ (act E i) :=
  (act_adapted E i).isStronglyPredictable_of_leftContinuous
    fun ω _ ↦ (act_continuous E i ω).continuousWithinAt

theorem act_nonneg : ∀ᵐ ω ∂μ, ∀ i t, 0 ≤ act E i t ω :=
  E.observed.physical.mono fun _ h i t ↦ (h () t).1 i

theorem actDrift_integrable (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ actDrift E i s ω) (Ioc 0 H) timeMeasure := by
  filter_upwards [GivenCompleteHistory.finite_horizon_dynamics E] with ω h
  obtain ⟨k, _, hk⟩ := h H
  let P : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inr (.inl i))
  exact P.integrable_comp (hk ()).1

/-- Normalize the stochastic remainder of I on the original complete path.
The relation and value innovations remain the remainders of their own live
equations, against all original sources. -/
def activityDriver (G : Fin N → ℝ) (i : Fin N) (t : ℝ≥0) (ω : Ω) : ℝ :=
  coordinateInnovation E () (.inr (.inl i)) t ω / G i

/-- B10.10 on the full original filtration, for the finite activity vector. -/
structure ActivityNoise (G : Fin N → ℝ) : Prop where
  positive : ∀ i, 0 < G i
  brownian : BrownianFiltration μ ℱ (activityDriver E G)

variable {E} {G : Fin N → ℝ}

/-- I with the actual floor push and the normalized original innovation. -/
theorem act_equation (C : ActivityNoise E G) (i : Fin N) (s : ℝ≥0) (ω : Ω) :
    act E i s ω = act E i 0 ω +
      (∫ t in Ioc 0 s, actDrift E i t ω ∂timeMeasure) +
      G i * activityDriver E G i s ω + E.observed.push () s ω (.inr (.inl i)) := by
  unfold activityDriver
  rw [mul_div_cancel₀ _ (C.positive i).ne']
  unfold coordinateInnovation
  change act E i s ω = act E i 0 ω + _ +
    (act E i s ω - act E i 0 ω - (∫ t in Ioc 0 s, actDrift E i t ω ∂timeMeasure) -
      E.observed.push () s ω (.inr (.inl i))) + _
  ring

theorem act_floor (floor : A674GeneralNoise.FloorOnly E) (i : Fin N) :
    ∀ᵐ ω ∂μ, let K := fun t ↦ E.observed.push () t ω (.inr (.inl i))
      K 0 = 0 ∧ Continuous K ∧ Monotone K ∧
        ∀ s t, s ≤ t → (∀ v ∈ Icc s t, 0 < act E i v ω) → K s = K t := by
  filter_upwards [E.normal.net, E.normal.upper_absent, E.normal.zero,
    E.normal.lower_monotone, E.normal.lower_support] with ω hnet habs hzero hmono hsupp
  let c : CoordinateIndex (Fin N) n T Λ := .inr (.inl i)
  have hK (t : ℝ≥0) : E.observed.push () t ω c = E.normal.lower () t ω c := by
    rw [hnet () t, Pi.sub_apply, habs () c (floor.upper () c) t, sub_zero]
  change let K := fun t ↦ E.observed.push () t ω c
    K 0 = 0 ∧ Continuous K ∧ Monotone K ∧
      ∀ s t, s ≤ t → (∀ v ∈ Icc s t, 0 < act E i v ω) → K s = K t
  dsimp only
  refine ⟨?_, (continuous_apply c).comp (E.observed.push_continuous () ω), ?_, ?_⟩
  · rw [hK, (hzero ()).1, Pi.zero_apply]
  · rw [funext hK]
    exact hmono () c
  · intro s t hst hpos
    rw [hK, hK]
    exact hsupp () c 0 (floor.activity () i) s t hst hpos

variable (E)

/-- All I–III coordinate innovations are identified on exhausting original
windows. The retained rows are the declared amplitudes of this path, on
its actual input and native pulse. -/
theorem original_innovations : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ k : ℕ,
    H ≤ (E.equations.window k).time ω ∧
    (∀ (t : ℝ≥0), t ≤ H → ∀ c,
      coordinateInnovation E () c t ω = rowCont hB k ((E.equations.window k).rows () c) t ω) ∧
    ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), ∀ c j,
      (E.equations.window k).rows () c j (t, ω) =
        (member E).amplitude (E.observed.path () t ω, E.observed.input t ω (),
          E.observed.rawMode t ω ()) c j := by
  filter_upwards [E.equations.coverage, ae_all_iff.mpr (window_innovation E),
    ae_all_iff.mpr (fun k : ℕ ↦ (E.equations.window k).rows_native)] with ω hcov he hr H
  obtain ⟨k, hk⟩ := hcov H
  have hH := hk.trans ((E.equations.window k).time_le ω)
  refine ⟨k, hk, ?_, ?_⟩
  · intro t ht c
    simpa only [min_eq_left (ht.trans hk)] using he k () t (ht.trans hH) c
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hH) (hr k),
      ae_restrict_mem measurableSet_Ioc] with t ht htH c j
    simpa only [ite_eq_left (htH.2.trans hk)] using ht () c j

/-- The activity total measures the current state of the carried run. -/
def actMoment (E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, act E i t ω ^ 2

theorem actMoment_adapted (E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB) (t : ℝ≥0) :
    Measurable[ℱ t] (actMoment E t) := by
  unfold actMoment
  exact Finset.measurable_sum _ fun i _ ↦ ((act_adapted E i t).measurable).pow_const 2

theorem actMoment_continuous (E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB) (ω : Ω) :
    Continuous (fun t ↦ actMoment E t ω) :=
  continuous_finsetSum _ fun i _ ↦ (act_continuous E i ω).pow 2

theorem actMoment_at_measurable (E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun ω ↦ actMoment E (τ ω) ω) := by
  have ha : StronglyAdapted ℱ (actMoment E) :=
    fun t ↦ (actMoment_adapted E t).stronglyMeasurable
  exact GroupsWorld.measurable_progressive_sample
    (ha.isStronglyProgressive_of_continuous (actMoment_continuous E)) hτ

/-- The finite equilibrium bound in (B10.2) and (B10.3). -/
def momentStar (E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB) (G : Fin N → ℝ) : ℝ :=
  ∑ i, ((1 - (member E).drift.activity.g)^2 + (G i)^2 / (member E).drift.activity.ν)

theorem momentStar_pos (C : ActivityNoise E G) (i : Fin N) : 0 < momentStar E G := by
  unfold momentStar
  have hν := (member E).drift.activity.ν_pos
  have hG := C.positive i
  exact Finset.sum_pos' (fun k _ ↦ by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

end
end MindFormal.A1648OwnNoiseOmission
