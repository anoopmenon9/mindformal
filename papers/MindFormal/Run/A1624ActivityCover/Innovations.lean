/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1046GeneralNoiseAttention.MomentIto
import MindFormal.Tools.A699Shared.VectorBrownian

set_option linter.style.header false

namespace MindFormal.A1624ActivityCover

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration A699Shared
open A1046GeneralNoiseAttention
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

local instance probability (E : NoiseExperiment Ω N n T Λ J 𝒩) :
    IsProbabilityMeasure E.ground.μ := E.ground.probability

/-- The original predictable activity loadings of an admitted noise case.
The driver identity is the original noise equation. The bracket densities
encode the constant innovation sizes and orthogonality along this run. -/
structure ActivityLoadings (E : NoiseExperiment Ω N n T Λ J 𝒩) (G : Fin N → ℝ) where
  row : (H : ℝ≥0) → Fin N → OriginalRow E.ground.filtration E.ground.μ H J
  original : ∀ H i, ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ H,
    (𝒩.driver E.noise).path t ω (.inr (.inl i)) =
      rowCont (groundBasis E) H (row H i) t ω
  cross : ∀ H i k,
    rowCovDensity (row H i) (row H k) =ᵐ[predMeasure E.ground.filtration E.ground.μ H]
      fun _ ↦ if i = k then (G i) ^ 2 else 0

variable (E : NoiseExperiment Ω N n T Λ J 𝒩) {G : Fin N → ℝ}

/-- The normalized native driver uses precisely the existing noise case. -/
def normalized (G : Fin N → ℝ) (i : Fin N) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (G i)⁻¹ * (𝒩.driver E.noise).path t ω (.inr (.inl i))

theorem ActivityLoadings.energy (D : ActivityLoadings E G) (H : ℝ≥0) (i : Fin N) :
    rowEnergyDensity (D.row H i) =ᵐ[predMeasure E.ground.filtration E.ground.μ H]
      fun _ ↦ (G i) ^ 2 := by
  simpa only [rowCovDensity_self, ite_true] using D.cross H i i

/-- Constant sizes and zero cross-variation derive standard Brownian
coordinates and independence of their future from the full native past. -/
theorem ActivityLoadings.brownian (D : ActivityLoadings E G) (hG : ∀ i, 0 < G i) :
    BrownianFiltration E.ground.μ E.ground.filtration (normalized E G) := by
  classical
  apply brownianFiltration_of_orthonormal_rows (groundBasis E)
  · intro i t
    exact ((𝒩.driver E.noise).adapted (.inr (.inl i)) t).const_mul _
  · intro i
    filter_upwards [(𝒩.driver E.noise).continuous] with ω hω
    exact ((continuous_apply _).comp hω).const_mul _
  · intro H
    let f (i : Fin N) := (G i)⁻¹ • D.row H i
    refine ⟨f, ?_, ?_⟩
    · intro i k
      have hs (l : Fin N) (j : J) : ∀ᵐ z ∂predMeasure E.ground.filtration E.ground.μ H,
          f l j z = (G l)⁻¹ * D.row H l j z := Lp.coeFn_smul _ _
      filter_upwards [D.cross H i k, ae_all_iff.mpr (hs i), ae_all_iff.mpr (hs k)]
        with z hc hi hk
      have he : rowCovDensity (f i) (f k) z =
          ((G i)⁻¹ * (G k)⁻¹) * rowCovDensity (D.row H i) (D.row H k) z := by
        simp only [rowCovDensity, tsum_fintype, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hi j, hk j]
        ring
      rw [he, hc]
      split_ifs with h
      · subst k
        field_simp [(hG i).ne']
      · simp
    · intro i t ht
      filter_upwards [D.original H i, rowCont_smul (groundBasis E) H (G i)⁻¹ (D.row H i)]
        with ω ho hs
      rw [normalized, ho t ht, hs t]

/-- The same normalized Brownian coordinates recover the actual activity
increments in the clock-carrying physical run on one common event. -/
theorem normalized_increment (hG : ∀ i, 0 < G i) :
    ∀ᵐ ω ∂E.ground.μ, ∀ i s t,
      (E.data.toPhysicalNoiseData.globalData ω).driver t (.inr (.inl i)) -
        (E.data.toPhysicalNoiseData.globalData ω).driver s (.inr (.inl i)) =
      G i * (normalized E G i t ω - normalized E G i s ω) := by
  filter_upwards [physicalBrownian_good_ae E.data.toPhysicalNoiseData] with ω hg i s t
  rw [primitive_driver E hg, primitive_driver E hg]
  simp only [normalized]
  field_simp [(hG i).ne']

/-- The original fixed-row interface gives the same native loadings whenever
its constant activity coefficient vectors have the stated Gram matrix. -/
def ActivityLoadings.of_constant [∀ i : Fin N, ActivityRow E i]
    (hgram : ∀ i k, ∑ j, actRow E i j * actRow E k j = if i = k then (G i) ^ 2 else 0) :
    ActivityLoadings E G where
  row H i := constantOriginalRow H (actRow E i)
  original H i := by
    filter_upwards [ActivityRow.original (E := E) (i := i),
      constantOriginalRow_integral (groundBasis E) H (actRow E i),
      (𝒩.driver E.noise).zero] with ω ho hc hz t ht
    rw [ho t, hc t, min_eq_left ht]
    have hzero : (0 : ℝ) = loadedSum (actRow E i) E.ground.brownian 0 ω :=
      (congrFun hz (.inr (.inl i))).symm.trans (ho 0)
    unfold loadedSum at hzero ⊢
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← hzero, sub_zero]
  cross H i k := by
    have hc (l : Fin N) (j : J) :
        ∀ᵐ z ∂predMeasure E.ground.filtration E.ground.μ H,
          constantOriginalRow H (actRow E l) j z = actRow E l j :=
      coeFn_constRow (ℱ := E.ground.filtration) (μ := E.ground.μ) H (actRow E l j)
    filter_upwards [ae_all_iff.mpr (hc i), ae_all_iff.mpr (hc k)] with z hi hk
    simp only [rowCovDensity, tsum_fintype, hi, hk, hgram]

end
end MindFormal.A1624ActivityCover
