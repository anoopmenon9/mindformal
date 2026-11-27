/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.NativeRun
import MindFormal.Run.A1043LongRunAttention.CoverBlock
import MindFormal.Tools.A1624ActivityCover.Plan
import MindFormal.Tools.A1624ActivityCover.StepControl
import MindFormal.Tools.A1624ActivityCover.Tube

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover

noncomputable section

open Set MeasureTheory ProbabilityTheory A1043LongRunAttention
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Run hB N n T Λ)

/-- Each stage consists of the full ramp and the native focus pause. -/
def stageLen : ℝ≥0 :=
  ⟨ramp (mind E).activity.ν + (mind E).pause true,
    add_nonneg (ramp_pos (mind E).activity.ν_pos).le
      ((E.admitted ()).pause_positive true).le⟩

theorem stageLen_pos : 0 < stageLen E :=
  add_pos (ramp_pos (mind E).activity.ν_pos) ((E.admitted ()).pause_positive true)

/-- The printed block length. -/
def blockLen : ℝ≥0 := N * stageLen E

theorem blockLen_pos (hN : 0 < N) : 0 < blockLen E :=
  mul_pos (by exact_mod_cast hN) (stageLen_pos E)

def blockDecay : ℝ := Real.exp (-(mind E).activity.ν * blockLen E)

theorem blockDecay_lt_one (hN : 0 < N) : blockDecay E < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr
    (mind E).activity.ν_pos) (blockLen_pos E hN))

theorem blockDecay_pos : 0 < blockDecay E := Real.exp_pos _

/-- The printed price using the activity-coordinate innovation sizes. -/
def blockPrice (G : Fin N → ℝ) (h b : ℝ) : ℝ :=
  (8 / (3 * Real.pi)) ^ N * Real.exp (-(blockLen E : ℝ) *
    ∑ i, (Real.pi ^ 2 * G i ^ 2 / (8 * h ^ 2) +
      (mind E).activity.ν ^ 2 * b ^ 2 / (2 * G i ^ 2)))

theorem blockPrice_pos (G : Fin N → ℝ) (h b : ℝ) : 0 < blockPrice E G h b :=
  mul_pos (pow_pos (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)) _)
    (Real.exp_pos _)

/-- Dividing the physical slopes by their own innovation sizes gives the
control on standard Brownian coordinates. -/
def coverSlopes (G : Fin N → ℝ) (b : ℝ) (i k : Fin N) : ℝ :=
  (mind E).activity.ν * b * coverDir (k : ℕ) i / G i

theorem cover_primitive (G : Fin N → ℝ) (b : ℝ) (i : Fin N)
    (t : ℝ≥0) (ht : t ≤ blockLen E) :
    primitive (blockLen E) (stageSlopes (stageLen E) (coverSlopes E G b)) i t =
      coverPath (mind E).activity.ν ((mind E).pause true) b N i (t : ℝ) / G i := by
  change primitive ((N : ℝ≥0) * stageLen E) (stageSlopes (stageLen E) (coverSlopes E G b))
    i t = _
  rw [primitive_stageSlopes _ _ _ _ ht]
  simp only [coverPath, planPath, coverSlopes, stageLen]
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  exact div_mul_eq_mul_div _ _ _

/-- The exact squared norm of the full normalized plan. -/
theorem cover_energy (G : Fin N → ℝ) (b : ℝ) :
    (energy (blockLen E) (stageSlopes (stageLen E) (coverSlopes E G b)) : ℝ) =
      (blockLen E : ℝ) *
        ∑ i, (mind E).activity.ν ^ 2 * b ^ 2 / G i ^ 2 := by
  apply energy_stageSlopes _ (stageLen_pos E)
  intro i k
  unfold coverSlopes coverDir
  split_ifs <;> ring

/-- The unequal-radius tube around the deterministic control on the compact block interval. -/
def coverTube (G : Fin N → ℝ) (h b : ℝ) :
    Set (Fin N → C(Icc (0 : ℝ≥0) (blockLen E), ℝ)) :=
  {p | ∀ i, ‖p i - (⟨fun t ↦
      primitive (blockLen E) (stageSlopes (stageLen E) (coverSlopes E G b)) i t,
      (continuous_primitive _ _ i).comp continuous_subtype_val⟩ :
      C(Icc (0 : ℝ≥0) (blockLen E), ℝ))‖ < h / G i}

theorem coverTube_measurable (G : Fin N → ℝ) (h b : ℝ) :
    MeasurableSet (coverTube E G h b) := by
  simp only [coverTube, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_lt ((measurable_pi_apply i).sub_const _).norm measurable_const

theorem coverTube_pointwise (G : Fin N → ℝ) {h b : ℝ} (hG : ∀ i, 0 < G i) (hh : 0 < h)
    {p : Fin N → C(Icc (0 : ℝ≥0) (blockLen E), ℝ)} :
    p ∈ coverTube E G h b ↔ ∀ i (t : Icc (0 : ℝ≥0) (blockLen E)),
      |p i t - coverPath (mind E).activity.ν ((mind E).pause true) b N i
        (t : ℝ≥0) / G i| < h / G i := by
  simp only [coverTube, mem_ofPred_eq]
  apply forall_congr'
  intro i
  rw [ContinuousMap.norm_lt_iff _ (div_pos hh (hG i))]
  simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, Real.norm_eq_abs]
  exact forall_congr' fun t ↦ by rw [cover_primitive E G b i t t.2.2]

private theorem lowerFactor_exponential {z : ℝ} (hz : 0 ≤ z) :
    8 / (3 * Real.pi) * Real.exp (-z) ≤ BrownianAbsorption.lowerFactor z := by
  have he : Real.exp (-(z * 9)) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith)
  unfold BrownianAbsorption.lowerFactor
  have hp := Real.pi_pos
  field_simp [hp.ne']
  nlinarith

variable {W : Fin N → ℝ≥0 → Ω → ℝ}

/-- The Brownian path over the block lies in the planned tube with at least
the printed price. The centered factor occurs once and the energy is halved. -/
theorem coverTube_price {ℋ : Filtration ℝ≥0 mΩ} (hW : BrownianFiltration μ ℋ W)
    (hN : 0 < N) (G : Fin N → ℝ) {h b : ℝ} (hG : ∀ i, 0 < G i) (hh : 0 < h) :
    ENNReal.ofReal (blockPrice E G h b) ≤
      μ (sourcePaths hW (blockLen E) ⁻¹' coverTube E G h b) := by
  let L := blockLen E
  let f := stageSlopes (stageLen E) (coverSlopes E G b)
  let r := fun i ↦ h / G i
  have hL : 0 < L := blockLen_pos E hN
  have hr (i) : 0 < r i := div_pos hh (hG i)
  let Z := fun i ↦ BrownianAbsorption.ell (L : ℝ) (r i)
  have hZ (i) : 0 < Z i := BrownianAbsorption.ell_pos hL (hr i)
  have hZeq (i) : Z i = (L : ℝ) * (Real.pi ^ 2 * G i ^ 2 / (8 * h ^ 2)) := by
    dsimp [Z, r, BrownianAbsorption.ell]
    field_simp [hh.ne', (hG i).ne']
  have hprice : blockPrice E G h b =
      (∏ i, (8 / (3 * Real.pi)) * Real.exp (-Z i)) *
        Real.exp (-(energy L f : ℝ) / 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, mul_assoc, ← Real.exp_add, cover_energy]
    unfold blockPrice
    congr 2
    simp only [hZeq, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    have he (i : Fin N) :
        (mind E).activity.ν ^ 2 * b ^ 2 / (2 * G i ^ 2) =
          (1 / 2) * ((mind E).activity.ν ^ 2 * b ^ 2 / G i ^ 2) := by ring
    simp_rw [he, ← Finset.mul_sum]
    ring
  have hle : blockPrice E G h b ≤
      (∏ i, BrownianAbsorption.lowerFactor (Z i)) * Real.exp (-(energy L f : ℝ) / 2) := by
    rw [hprice]
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ ?_ ?_) (Real.exp_pos _).le
    · intro i _
      exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) Real.pi_pos.le))
        (Real.exp_pos _).le
    · exact fun i _ ↦ lowerFactor_exponential (hZ i).le
  have hμ := hle.trans (translated_anisotropic_half_energy_lower_bound hW hL f r hr).2
  have he := measure_congr (corrected_anisotropic_version hW L f r hr)
  change μ (sourcePaths hW L ⁻¹' coverTube E G h b) =
    μ {ω | ∀ i, ∀ t ≤ L, |W i t ω - primitive L f i t| < r i} at he
  rw [he]
  exact (ENNReal.ofReal_le_ofReal hμ).trans_eq
    (ENNReal.ofReal_toReal (measure_ne_top _ _))

end
end MindFormal.A1647OwnNoiseCover
