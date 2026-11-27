/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1043LongRunAttention.Plan
import MindFormal.Tools.DeterministicBrownianShift.ContinuousPath

set_option linter.style.header false

namespace MindFormal.DeterministicBrownianShift.Joint

noncomputable section

open Set MeasureTheory Filter ItoFiltration MathFin.WienerIntegralL2
open A1043LongRunAttention
open scoped NNReal ENNReal InnerProductSpace

variable {N : ℕ} {I : Type*}

/-- A successive interval of the deterministic control. -/
def controlStage (d : ℝ≥0) (k : Fin N) : StepIndex (N * d) :=
  ⟨((k : ℕ) * d, ((k : ℕ) + 1) * d),
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k.val) bot_le,
    mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt) bot_le⟩

@[simp] theorem controlStage_interval (d : ℝ≥0) (k : Fin N) :
    (controlStage d k).interval =
      Ioc ((k : ℕ) * (d : ℝ)) (((k : ℕ) + 1) * (d : ℝ)) := by
  simp [controlStage, StepIndex.interval, StepIndex.lo, StepIndex.hi]

/-- The complete vector of time-L² controls with a constant slope on each stage. -/
def stageSlopes (d : ℝ≥0) (w : I → Fin N → ℝ) (i : I) :
    Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) ((N : ℝ≥0) * d : ℝ≥0))) :=
  ∑ k : Fin N, w i k • stepIndicatorLp (N * d) (controlStage d k)

private theorem stageSlopes_ae (d : ℝ≥0) (w : I → Fin N → ℝ) (i : I) :
    (stageSlopes d w i : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (0 : ℝ) ((N : ℝ≥0) * d : ℝ≥0))]
      fun t ↦ ∑ k, (controlStage d k).interval.indicator (fun _ ↦ w i k) t := by
  have h (k : Fin N) :
      ⇑(w i k • stepIndicatorLp (N * d) (controlStage d k)) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) ((N : ℝ≥0) * d : ℝ≥0))]
          (controlStage d k).interval.indicator (fun _ ↦ w i k) := by
    have hone : ⇑(stepIndicatorLp (N * d) (controlStage d k)) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) ((N : ℝ≥0) * d : ℝ≥0))]
        (controlStage d k).interval.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_smul (w i k) (stepIndicatorLp (N * d) (controlStage d k)),
      hone] with t ht hs
    rw [ht]
    change w i k * stepIndicatorLp (N * d) (controlStage d k) t = _
    rw [show stepIndicatorLp (N * d) (controlStage d k) t = _ from hs]
    by_cases hm : t ∈ (controlStage d k).interval
    · rw [indicator_of_mem hm, indicator_of_mem hm, mul_one]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, mul_zero]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun k : Fin N ↦ w i k • stepIndicatorLp (N * d) (controlStage d k)),
    ae_all_iff.mpr h] with t ht hs
  rw [stageSlopes, ht]
  exact Finset.sum_congr rfl fun k _ ↦ hs k

/-- The primitive of the stage slopes is a continuous clipped-linear plan. -/
theorem primitive_stageSlopes (d : ℝ≥0) (w : I → Fin N → ℝ) (i : I)
    (t : ℝ≥0) (ht : t ≤ N * d) :
    primitive (N * d) (stageSlopes d w) i t =
      ∑ k, w i k * clipD d ((t : ℝ) - (k : ℕ) * (d : ℝ)) := by
  let A := Ioc (0 : ℝ) (t : ℝ)
  have hsub : A ⊆ Ioc (0 : ℝ) ((N : ℝ≥0) * d : ℝ≥0) :=
    Ioc_subset_Ioc_right (by exact_mod_cast ht)
  unfold primitive
  rw [min_eq_left ht, integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
    (((ae_restrict_iff' measurableSet_Ioc).mp (stageSlopes_ae d w i)).mono
      fun _ h hx ↦ h (hsub hx)))]
  change ∫ x in A, (∑ k, (controlStage d k).interval.indicator (fun _ ↦ w i k) x) = _
  rw [integral_finsetSum _ fun k _ ↦
    (integrable_const (μ := volume.restrict A) (w i k)).indicator
      (controlStage d k).measurableSet_interval]
  apply Finset.sum_congr rfl
  intro k _
  rw [setIntegral_indicator (controlStage d k).measurableSet_interval, setIntegral_const]
  have hk0 : (0 : ℝ) ≤ (k : ℕ) * (d : ℝ) := by positivity
  rw [controlStage_interval, inter_comm, Ioc_inter_Ioc, max_eq_left hk0, Real.volume_real_Ioc]
  simp only [smul_eq_mul]
  have he : max (min (((k : ℕ) + 1) * (d : ℝ)) (t : ℝ) - (k : ℕ) * (d : ℝ)) 0 =
      clipD d ((t : ℝ) - (k : ℕ) * (d : ℝ)) := by
    rw [clipD, ← min_sub_sub_right]
    simp only [add_mul, one_mul, add_sub_cancel_left]
    rcases le_total (t - (k : ℕ) * (d : ℝ)) d with h | h
    · rw [min_eq_right h, min_eq_left (max_le h d.coe_nonneg)]
    · rw [min_eq_left h, max_eq_left d.coe_nonneg, min_eq_right (h.trans (le_max_left _ _))]
  rw [he, mul_comm]

private theorem stage_exists (d : ℝ≥0) (hd : 0 < d) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) ((N : ℝ≥0) * d : ℝ≥0)) :
    ∃ k : Fin N, t ∈ (controlStage d k).interval := by
  let c := ⌈t / (d : ℝ)⌉₊
  have hd' : 0 < (d : ℝ) := hd
  have ht' : 0 < t / (d : ℝ) := div_pos ht.1 hd'
  have hc : 0 < c := Nat.ceil_pos.mpr ht'
  have hN : c ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hd').mpr (by exact_mod_cast ht.2))
  let k : Fin N := ⟨c - 1, by omega⟩
  have hkc : (k : ℕ) + 1 = c := Nat.sub_add_cancel hc
  refine ⟨k, ?_⟩
  rw [controlStage_interval]
  refine ⟨(lt_div_iff₀ hd').mp ?_, (div_le_iff₀ hd').mp ?_⟩
  · have h := Nat.ceil_lt_add_one ht'.le
    change (c : ℝ) < t / (d : ℝ) + 1 at h
    have he : ((k : ℕ) : ℝ) + 1 = (c : ℝ) := by exact_mod_cast hkc
    linarith
  · have h := Nat.le_ceil (t / (d : ℝ))
    have he : ((k : ℕ) : ℝ) + 1 = (c : ℝ) := by exact_mod_cast hkc
    simpa only [he] using h

private theorem stage_unique {d : ℝ≥0} {t : ℝ} {k l : Fin N}
    (hk : t ∈ (controlStage d k).interval) (hl : t ∈ (controlStage d l).interval) : k = l := by
  rw [controlStage_interval] at hk hl
  apply Fin.ext
  by_contra h
  rcases lt_or_gt_of_ne h with hkl | hlk
  · exact (not_lt_of_ge (hk.2.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hkl) d.coe_nonneg))) hl.1
  · exact (not_lt_of_ge (hl.2.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hlk) d.coe_nonneg))) hk.1

variable [Fintype I]

/-- If each coordinate has constant squared slope across stages, the energy
is the full horizon times the sum of those squared slopes. -/
theorem energy_stageSlopes (d : ℝ≥0) (hd : 0 < d) (w : I → Fin N → ℝ)
    (q : I → ℝ) (hq : ∀ i k, (w i k) ^ 2 = q i) :
    (energy (N * d) (stageSlopes d w) : ℝ) = ((N : ℝ≥0) * d : ℝ≥0) * ∑ i, q i := by
  rw [energy_coe, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have ha := ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) ((N : ℝ≥0) * d : ℝ≥0))
    measurableSet_Ioc
  have he : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) ((N : ℝ≥0) * d : ℝ≥0)),
      ⟪stageSlopes d w i t, stageSlopes d w i t⟫_ℝ = q i := by
    filter_upwards [stageSlopes_ae d w i, ha] with t ht hs
    obtain ⟨k, hk⟩ := stage_exists d hd hs
    rw [ht, Finset.sum_eq_single k]
    · rw [indicator_of_mem hk, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hq]
    · intro l _ hl
      exact indicator_of_notMem (fun h ↦ hl (stage_unique h hk)) _
    · simp
  rw [integral_congr_ae he, setIntegral_const, Real.volume_real_Ioc_of_le (by positivity),
    sub_zero, smul_eq_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : I → ℝ≥0 → Ω → ℝ}

open ProbabilityTheory

/-- The actual completed linear integral of the piecewise-constant slopes
is the finite sum of the original Brownian endpoint increments. -/
theorem linearIntegral_stageSlopes (hB : BrownianFiltration μ ℱ B)
    (d : ℝ≥0) (w : I → Fin N → ℝ) :
    (linearIntegral hB (N * d) (stageSlopes d w) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ∑ i, ∑ k, w i k * (B i (((k : ℕ) + 1) * d) ω - B i ((k : ℕ) * d) ω) := by
  let H : ℝ≥0 := N * d
  let f (i : I) (k : Fin N) := w i k •
    wienerIncrementLp (B i) (hB.brownian i).toIsPreBrownianReal (controlStage d k)
  have hl : linearIntegral hB H (stageSlopes d w) = ∑ i, ∑ k, f i k := by
    rw [linearIntegral_eq, itoVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [stageSlopes, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, map_smul, ito_deterministic_stepIndicator]
  have h (i : I) (k : Fin N) : (f i k : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ w i k * (B i (((k : ℕ) + 1) * d) ω - B i ((k : ℕ) * d) ω) := by
    filter_upwards [Lp.coeFn_smul (w i k)
        (wienerIncrementLp (B i) (hB.brownian i).toIsPreBrownianReal (controlStage d k)),
      (memLp_increment_two (hB.brownian i).toIsPreBrownianReal
        (controlStage d k)).coeFn_toLp] with ω hω hinc
    rw [hω]
    exact congrArg (fun x : ℝ ↦ w i k * x) hinc
  change ⇑(linearIntegral hB H (stageSlopes d w)) =ᵐ[μ] _
  rw [hl]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ ∑ k, f i k),
    ae_all_iff.mpr (fun i ↦ Lp.coeFn_fun_finsetSum Finset.univ (f i)),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (h i))] with ω hω hi hk
  rw [hω]
  exact Finset.sum_congr rfl fun i _ ↦ (hi i).trans
    (Finset.sum_congr rfl fun k _ ↦ hk i k)

end
end MindFormal.DeterministicBrownianShift.Joint
