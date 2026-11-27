/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A674GeneralNoise.Continuation
import MindFormal.Run.GivenCompleteHistory.Native
import MindFormal.Run.CountableScopeRepair.CompleteProjection
import MindFormal.Tools.CountableScopeRepair.Uniqueness
import MindFormal.Tools.GroupsWorld.FiniteStateBrackets

set_option linter.style.header false

namespace MindFormal.A1647OwnNoiseCover

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory ItoFiltration
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- A single physical mind on a possibly countable original Brownian ground. -/
abbrev Run (hB : BrownianFiltration μ ℱ B) (N n : ℕ) (T Λ : Type*)
    [Fintype T] [Fintype Λ] :=
  CompleteExperiment (A := Unit) (N := fun _ ↦ N) (n := fun _ ↦ n)
    (V := fun _ ↦ T) (Λ := fun _ ↦ Λ) hB

variable (E : Run hB N n T Λ)

abbrev mind := E.observed.member ()
abbrev act (i : Fin N) (t : ℝ≥0) (ω : Ω) := activity E.observed () t ω i
abbrev actTarget (i : Fin N) (t : ℝ≥0) (ω : Ω) := target E.observed () t ω i
abbrev actDrift (i : Fin N) (t : ℝ≥0) (ω : Ω) :=
  (mind E).activity.ν * (actTarget E i t ω - act E i t ω)

abbrev originalInnovation :=
  CountableScopeRepair.CompleteProjection.coordinateInnovation E ()

theorem actTarget_bounds (i : Fin N) (t : ℝ≥0) (ω : Ω) :
    0 ≤ actTarget E i t ω ∧ actTarget E i t ω < 1 - (mind E).activity.g :=
  assembledTarget_bounds (mind E).drift _ _ _ i

theorem act_continuous (i : Fin N) (ω : Ω) : Continuous fun t ↦ act E i t ω :=
  activity_continuous E.observed () ω i

theorem act_adapted (i : Fin N) : StronglyAdapted ℱ (act E i) :=
  activity_adapted E.observed () i

theorem act_measurable (i : Fin N) (t : ℝ≥0) : Measurable (act E i t) :=
  ((act_adapted E i t).mono (ℱ.le t)).measurable

theorem act_nonneg : ∀ᵐ ω ∂μ, ∀ i t, 0 ≤ act E i t ω :=
  E.observed.physical.mono fun _ h i t ↦ (h () t).1 i

theorem act_predictable (i : Fin N) :
    IsStronglyPredictable ℱ (act E i) :=
  StronglyAdapted.isStronglyPredictable_of_leftContinuous (act_adapted E i)
    fun ω _ ↦ (act_continuous E i ω).continuousWithinAt

theorem actDrift_integrable (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ actDrift E i s ω) (Ioc 0 H) timeMeasure := by
  filter_upwards [GivenCompleteHistory.finite_horizon_dynamics E] with ω h
  obtain ⟨k, hk, hd⟩ := h H
  let L : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inr (.inl i))
  exact L.integrable_comp (hd ()).1

/-- The entering durations come from the strict past of the two native clocks.
A live IV pulse carries the same remaining time as its refractory release. -/
structure CarriedClocks : Prop where
  release_le : ∀ᵐ ω ∂μ, ∀ c, (E.observed.release () ω c : ℝ) ≤ (mind E).pause c
  pulse : ∀ᵐ ω ∂μ, (E.observed.release () ω true = 0 ∧ E.observed.pulseRemaining () ω = 0) ∨
    ∃ j : Fin N, 0 < E.observed.release () ω true ∧
      ∀ i, E.observed.pulseRemaining () ω i =
        if i = j then E.observed.release () ω true else 0

/-- The Brownian condition is on the actual normalized activity innovations
on the full original filtration. The primitive sources remain those of the run. -/
structure ActivityNoise (G : Fin N → ℝ) (W : Fin N → ℝ≥0 → Ω → ℝ) : Prop where
  positive : ∀ i, 0 < G i
  brownian : BrownianFiltration μ ℱ W
  original : ∀ᵐ ω ∂μ, ∀ i t, originalInnovation E (.inr (.inl i)) t ω = G i * W i t ω

/-- On a common event, the stopped integral for every coordinate is its own
original stochastic remainder, against its declared native rows. The same
event covers every finite time via the original exhaustion. -/
theorem own_windows :
    ∀ᵐ ω ∂μ,
      (∀ k : ℕ,
        (∀ᵐ s ∂timeMeasure.restrict (Ioc 0 (k : ℝ≥0)), ∀ c j,
          (E.equations.window k).rows () c j (s, ω) =
            if s ≤ (E.equations.window k).time ω then
              (mind E).amplitude (E.observed.path () s ω,
                E.observed.input s ω (), E.observed.rawMode s ω ()) c j else 0) ∧
        ∀ t : ℝ≥0, t ≤ k → ∀ c,
          originalInnovation E c (min t ((E.equations.window k).time ω)) ω =
            rowCont hB k ((E.equations.window k).rows () c) t ω) ∧
      ∀ H : ℝ≥0, ∃ k : ℕ, H ≤ (E.equations.window k).time ω := by
  have hn := ae_all_iff.mpr fun k : ℕ ↦ (E.equations.window k).rows_native
  have he := ae_all_iff.mpr fun k : ℕ ↦
    CountableScopeRepair.CompleteProjection.window_innovation E k
  filter_upwards [hn, he, E.equations.coverage] with ω hn he hc
  exact ⟨fun k ↦ ⟨(hn k).mono fun _ h c j ↦ h () c j,
    fun t ht c ↦ he k () t ht c⟩, hc⟩

theorem causal_at (ω : Ω) {t H : ℝ≥0} (ht : t ≤ H) :
    E.observed.input t ω = E.receipts.emit t
      (fun a ↦ actionPast t (E.observed.records H ω a false).val) ω ∧
    E.observed.rawMode t ω () =
      residualPulse (E.observed.pulseRemaining () ω) ((mind E).pause true)
        (E.observed.records H ω () true).val t := by
  refine ⟨?_, focus_identity E.observed () ω ht⟩
  rw [E.receipts.actual]
  congr 1
  funext a
  exact E.observed.actionPast_horizon (Nat.le_ceil t) ht ω a

/-- An identically zero own innovation has zero stopped original row on
every native window, by the original quadratic-variation and isometry
identities. -/
private theorem row_zero_of_innovation_zero [Countable J]
    (c : CoordinateIndex (Fin N) n T Λ)
    (hz : ∀ᵐ ω ∂μ, ∀ t, originalInnovation E c t ω = 0) (k : ℕ) :
    (E.equations.window k).rows () c = 0 := by
  apply CountableScopeRepair.row_zero_of_boundedVariation hB k
  filter_upwards [hz, CountableScopeRepair.CompleteProjection.window_innovation E k]
    with ω hz he
  change eVariationOn (fun t ↦ rowCont hB k ((E.equations.window k).rows () c) t ω)
    (Icc 0 (k : ℝ≥0)) ≠ ⊤
  rw [eVariationOn.congr (g := fun _ ↦ (0 : ℝ))
    (fun t ht ↦ (he () t ht.2 c).symm.trans (hz _))]
  exact boundedVariationOn_const_real 0 _

variable [Countable J]

private theorem amplitude_zero_of_innovation_zero
    (c : CoordinateIndex (Fin N) n T Λ)
    (hz : ∀ᵐ ω ∂μ, ∀ t, originalInnovation E c t ω = 0) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 H),
      (mind E).amplitude (E.observed.path () s ω,
        E.observed.input s ω (), E.observed.rawMode s ω ()) c = 0 := by
  have hr (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 (k : ℝ≥0)), ∀ j,
      (E.equations.window k).rows () c j (s, ω) = 0 := by
    rw [row_zero_of_innovation_zero E c hz k]
    have h := CountableScopeRepair.ae_time_of_pred
      (Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ k))
    filter_upwards [h] with ω hw
    filter_upwards [hw] with s hs j
    simpa using hs
  filter_upwards [own_windows E, ae_all_iff.mpr hr] with ω ⟨hn, hcov⟩ hr H
  obtain ⟨k, hk⟩ := hcov H
  have hs : Ioc 0 H ⊆ Ioc 0 (k : ℝ≥0) :=
    Ioc_subset_Ioc le_rfl (hk.trans ((E.equations.window k).time_le ω))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (hn k).1,
    ae_restrict_of_ae_restrict_of_subset hs (hr k), ae_restrict_mem measurableSet_Ioc]
    with s he h0 hst
  funext j
  simpa only [ite_eq_left (hst.2.trans hk), Pi.zero_apply] using
    (he c j).symm.trans (h0 j)

omit [Countable J] in
private theorem actual_domain :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (E.observed.path () t ω, E.observed.input t ω (), E.observed.rawMode t ω ()) ∈
        instanceArgumentDomain := by
  filter_upwards [E.observed.physical] with ω h t
  exact ⟨h () t, fun i ↦ E.observed.input_nonnegative t ω () i,
    E.observed.rawMode_binary t ω ()⟩

/-- C2 excludes the old zero-driver relation even for a single relation.
This uses the full original-source bracket, with no rank assumption. -/
theorem relation_innovation_ne_zero (i j : Fin N) :
    ¬ ∀ᵐ ω ∂μ, ∀ t, originalInnovation E (.inl (i, j)) t ω = 0 := by
  intro hz
  have h := amplitude_zero_of_innovation_zero E (.inl (i, j)) hz
  have hf : ∀ᵐ ω ∂μ, False := by
    filter_upwards [actual_domain E, h] with ω hd he
    have hem : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 1), False :=
      (he 1).mono fun s hs ↦ (E.admitted ()).relation_noise_present _ (hd s) i j hs
    have hm := ae_iff.mp hem
    simp [MathFin.ItoIntegralL2.timeMeasure_Ioc] at hm
  have hzμ : μ = 0 := by simpa using hf
  have hu := measure_univ (μ := μ)
  rw [hzμ] at hu
  simp at hu

/-- C2 excludes a zero innovation for the whole value matrix of any content
and horizon. Individual components of that matrix may vanish. -/
theorem value_innovation_ne_zero (i : Fin N) (v : T) :
    ¬ ∀ᵐ ω ∂μ, ∀ b t, originalInnovation E (.inr (.inr (.inl (i, b, v)))) t ω = 0 := by
  intro hz
  have h := ae_all_iff.mpr fun b : Fin n ↦
    amplitude_zero_of_innovation_zero E (.inr (.inr (.inl (i, b, v))))
      (hz.mono fun _ h ↦ h b)
  have hf : ∀ᵐ ω ∂μ, False := by
    filter_upwards [actual_domain E, h] with ω hd he
    have hem : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 1), False := by
      filter_upwards [ae_all_iff.mpr fun b ↦ he b 1] with s hs
      exact (E.admitted ()).value_noise_present _ (hd s) i v (funext fun b ↦ hs b)
    have hm := ae_iff.mp hem
    simp [MathFin.ItoIntegralL2.timeMeasure_Ioc] at hm
  have hzμ : μ = 0 := by simpa using hf
  have hu := measure_univ (μ := μ)
  rw [hzμ] at hu
  simp at hu

end
end MindFormal.A1647OwnNoiseCover
