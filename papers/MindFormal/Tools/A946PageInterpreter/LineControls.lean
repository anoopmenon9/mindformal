/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.DeterministicBrownianShift.TubePrice

set_option linter.style.header false

namespace MindFormal.A946PageInterpreter
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace
open DeterministicBrownianShift DeterministicBrownianShift.Joint
open MathFin.WienerIntegralL2

/-- Constant slopes as actual deterministic source integrands. -/
def lineControl {J : Type*} (H : ℝ≥0) (a : J → ℝ) (j : J) :
    Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) :=
  a j • stepIndicatorLp H ⟨(0, H), bot_le, le_rfl⟩

theorem lineControl_ae {J : Type*} (H : ℝ≥0) (a : J → ℝ) (j : J) :
    (lineControl H a j : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (0 : ℝ) (H : ℝ))]
      fun _ ↦ a j := by
  filter_upwards [Lp.coeFn_smul (a j) (stepIndicatorLp H ⟨(0,H), bot_le, le_rfl⟩),
    (show (stepIndicatorLp H ⟨(0,H), bot_le, le_rfl⟩ : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) (H : ℝ))]
        (Ioc (0 : ℝ) (H : ℝ)).indicator (fun _ ↦ (1 : ℝ)) from
      indicatorConstLp_coeFn), ae_restrict_mem measurableSet_Ioc] with s hs hi hmem
  change (a j • stepIndicatorLp H ⟨(0,H), bot_le, le_rfl⟩ :
    Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))) s = a j
  rw [hs]
  simp [hi, hmem]

theorem lineControl_primitive {J : Type*} (H : ℝ≥0) (a : J → ℝ) (j : J)
    (t : ℝ≥0) (ht : t ≤ H) :
    primitive H (lineControl H a) j t = a j * t := by
  have hs : Ioc (0 : ℝ) (t : ℝ) ⊆ Ioc (0 : ℝ) (H : ℝ) :=
    Ioc_subset_Ioc le_rfl (by exact_mod_cast ht)
  have he := ae_restrict_of_ae_restrict_of_subset hs (lineControl_ae H a j)
  rw [primitive, min_eq_left ht, integral_congr_ae he, integral_const,
    Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal t.coe_nonneg,
    smul_eq_mul, mul_comm]

theorem lineControl_energy {J : Type*} [Fintype J] (H : ℝ≥0) (a : J → ℝ) :
    (energy H (lineControl H a) : ℝ) = (H : ℝ) * ∑ j, (a j)^2 := by
  rw [energy_coe, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have he := (lineControl_ae H a j).mono fun s hs ↦
    show inner ℝ (lineControl H a j s) (lineControl H a j s) = (a j)^2 by
      simp only [hs, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae he, integral_const, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal H.coe_nonneg, smul_eq_mul]

/-- The constant-control likelihood uses the original terminal Brownian
values. It introduces no independent Gaussian realization. -/
theorem lineControl_integral {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (a : J → ℝ) :
    (linearIntegral hB H (lineControl H a) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ∑ j, a j * B j H ω := by
  classical
  have he : lineControl H a = ∑ j, a j • endpointIntegrand H j ⟨H, show H ≤ H from le_rfl⟩ := by
    funext j
    simp [lineControl, endpointIntegrand, Finset.sum_apply, Pi.smul_apply]
  rw [he, map_sum]
  simp only [map_smul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j ↦ a j • linearIntegral hB H (endpointIntegrand H j ⟨H, show H ≤ H from le_rfl⟩)),
    ae_all_iff.mpr (fun j ↦ Lp.coeFn_smul (a j)
      (linearIntegral hB H (endpointIntegrand H j ⟨H, show H ≤ H from le_rfl⟩))),
    ae_all_iff.mpr (fun j ↦ linearIntegral_endpoint hB H j ⟨H, show H ≤ H from le_rfl⟩)]
      with ω hs hsm hi
  rw [hs]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hsm j, Pi.smul_apply, smul_eq_mul, hi j]

end
end MindFormal.A946PageInterpreter
