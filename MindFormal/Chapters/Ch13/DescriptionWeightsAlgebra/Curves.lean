import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Fields
import MindFormal.Tools.DescriptionWeightsAlgebra.Endpoints
import MindFormal.Tools.DescriptionWeightsAlgebra.Derivatives
set_option linter.style.header false

namespace MindFormal.DescriptionWeights
noncomputable section
open DescriptionWeightsAlgebra Set
open scoped BigOperators
variable {C : Type*} [Fintype C] {σ : ℝ}

/-- These are equalities of the complete transformed fields throughout the
declared interval. Nonnegative remaining supports stay in each `Field`. -/
structure AffineFamily (χ g P K d : ℝ) (S : Set ℝ) (i : C) where
  field : ℝ → Field C σ
  own : ∀ p ∈ S, (field p).z i = P * (g + χ * p) + d
  total : ∀ p ∈ S, (field p).total = P + K

theorem family_read {χ g P K d : ℝ} {S : Set ℝ} {i : C}
    (F : AffineFamily (σ := σ) χ g P K d S i) (hχ : 0 < χ) (hP : P + K ≠ 0) :
    ∀ p ∈ S, (F.field p).weight χ g i =
      max (intercept χ g P K d + slope P K * p) 0 := by
  intro p hp
  rw [Field.weight_eq, F.own p hp, F.total p hp]
  exact affine_read hχ hP

theorem full_affine {χ g P K d : ℝ} {S : Set ℝ} {i : C}
    (F : AffineFamily (σ := σ) χ g P K d S i)
    (hχ : 0 < χ) (hP : 0 < P) (hPK : 0 < P + K) :
    (∀ p ∈ S, (F.field p).weight χ g i =
      max (intercept χ g P K d + slope P K * p) 0) ∧
    (0 < K →
      0 < slope P K ∧ slope P K < 1 ∧
      intercept χ g P K d / (1 - slope P K) = crossing χ g K d ∧
      (0 < intercept χ g P K d ∧ intercept χ g P K d < 1 - slope P K →
        0 < crossing χ g K d ∧ crossing χ g K d < 1 ∧
        (∀ p : ℝ, 0 < p → p < 1 →
          max (intercept χ g P K d + slope P K * p) 0 =
            intercept χ g P K d + slope P K * p ∧
          0 < intercept χ g P K d + slope P K * p ∧
          intercept χ g P K d + slope P K * p < 1 ∧
          max (intercept χ g P K d + slope P K * p) 0 - p =
            (1 - slope P K) * (crossing χ g K d - p) ∧
          (max (intercept χ g P K d + slope P K * p) 0 = p ↔ p = crossing χ g K d) ∧
          (p < max (intercept χ g P K d + slope P K * p) 0 ↔ p < crossing χ g K d) ∧
          (max (intercept χ g P K d + slope P K * p) 0 < p ↔ crossing χ g K d < p)) ∧
        ((max (intercept χ g P K d + slope P K * (1 / 3 : ℝ)) 0 < 1 / 3 ∧
          max (intercept χ g P K d + slope P K * (2 / 3 : ℝ)) 0 < 2 / 3) ↔
          crossing χ g K d < 1 / 3)) ∧
      (intercept χ g P K d ≤ 0 →
        (∀ p : ℝ, 0 < p → max (intercept χ g P K d + slope P K * p) 0 < p) ∧
        ∀ p : ℝ, p ≤ -intercept χ g P K d / slope P K →
          max (intercept χ g P K d + slope P K * p) 0 = 0) ∧
      (1 - slope P K ≤ intercept χ g P K d → ∀ p : ℝ, 0 < p → p < 1 →
        p ≤ max (intercept χ g P K d + slope P K * p) 0)) ∧
    (K = 0 → ∀ p ∈ S, 0 ≤ ((F.field p).z i) / (F.field p).total - g →
      (F.field p).weight χ g i - p = d / (χ * P)) ∧
    (K < 0 → 1 < slope P K) := by
  refine ⟨family_read F hχ hPK.ne', ?_, ?_, ?_⟩
  · intro hK
    have hb := slope_bounds hP hK
    have hc := crossing_formula (g := g) (d := d) hχ.ne' hK.ne' hPK.ne'
    refine ⟨hb.1, hb.2, hc, ?_, (affine_other_branches hb.1 hb.2).1,
      (affine_other_branches hb.1 hb.2).2⟩
    intro ha
    simpa only [hc] using affine_crossing hb.1 hb.2 ha.1 ha.2
  · intro hK p hp ha
    rw [Field.weight_eq, F.own p hp, F.total p hp]
    have ha' : 0 ≤ (P * (g + χ * p) + d) / P - g := by
      simpa [F.own p hp, F.total p hp, hK] using ha
    simpa [hK] using (affine_pool_branches hχ hP hPK).1 hK ha'
  · exact (affine_pool_branches (g := g) (d := d) (p := 0) hχ hP hPK).2

theorem pair_load (F : Field C σ) [DecidableEq C] (i j : C) (hij : i ≠ j) :
    F.total = (σ + ∑ k ∈ ({i, j} : Finset C)ᶜ, F.z k) + F.z i + F.z j := by
  have hs := Finset.sum_add_sum_compl ({i, j} : Finset C) F.z
  simp only [Finset.sum_pair hij] at hs
  unfold Field.total pool
  linarith

theorem actual_complement (F : Field C σ) [DecidableEq C] (i j : C)
    (hij : i ≠ j) {χ g : ℝ} (hσ : 0 < σ) (hχ : 0 < χ)
    (ha : 0 ≤ F.z i / F.total - g) (hb : 0 ≤ F.z j / F.total - g) :
    let L := σ + ∑ k ∈ ({i, j} : Finset C)ᶜ, F.z k
    F.weight χ g i + F.weight χ g j = (1 - L / F.total - 2 * g) / χ ∧
      (F.weight χ g i + F.weight χ g j < 1 ↔ L / F.total > 1 - 2 * g - χ) := by
  intro L
  have hP := F.total_pos hσ
  have hload := pair_load F i j hij
  have he : F.weight χ g i + F.weight χ g j = (1 - L / F.total - 2 * g) / χ := by
    rw [Field.weight_eq, Field.weight_eq, read_active ha, read_active hb]
    apply (eq_div_iff hχ.ne').mpr
    field_simp
    dsimp [L]
    nlinarith
  refine ⟨he, ?_⟩
  rw [he, div_lt_one hχ]
  constructor <;> intro h <;> linarith

theorem unequal_complement (F : Field C σ) (i j : C) {χ g P K d₁ d₂ p : ℝ}
    (hχ : 0 < χ) (hP : P + K ≠ 0)
    (hi : F.z i = P * (g + χ * p) + d₁)
    (hj : F.z j = P * (g + χ * (1 - p)) + d₂) (ht : F.total = P + K) :
    F.weight χ g i + F.weight χ g j =
      max (intercept χ g P K d₁ + slope P K * p) 0 +
      max (intercept χ g P K d₂ + slope P K * (1 - p)) 0 := by
  rw [Field.weight_eq, Field.weight_eq, hi, hj, ht, affine_read hχ hP, affine_read hχ hP]

end
end MindFormal.DescriptionWeights
