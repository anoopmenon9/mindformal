import MindFormal.Tools.BrownianMaximal
import MindFormal.Tools.BrownianFiltration
set_option linter.style.header false

/-! Original-source finite tubes for the explicit positive-noise pilots.
The event is defined from the Brownian paths, not supplied as a successful
native episode. Independence between the finitely many rows is unnecessary. -/

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Strict raw-innovation tube, simultaneously for all original sources. -/
def rawTube (B : J → ℝ≥0 → Ω → ℝ) (ε : J → ℝ) (H : ℝ≥0) (b : ℝ) : Set Ω :=
  {ω | ∀ j t, t ≤ H → |ε j * B j t ω| < b}

/-- The complete original-source failure bill, before any native bootstrap. -/
theorem finite_tube_failure (B : J → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) μ) (ε : J → ℝ) (hε : ∀ j, 0 < ε j)
    (H : ℝ≥0) (hH : 0 < H) (b : ℝ) (hb : 0 < b) :
    μ.real (rawTube B ε H b)ᶜ ≤
      ∑ j, 2 * Real.exp (-(b / ε j) ^ 2 / (2 * (H : ℝ))) := by
  classical
  let bad : J → Set Ω := fun j ↦ {ω | ∃ t ≤ H, b / ε j ≤ |B j t ω|}
  have hs : (rawTube B ε H b)ᶜ ⊆ ⋃ j, bad j := by
    intro ω hω
    simp only [rawTube, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨j, t, ht, h⟩ := hω
    apply mem_iUnion.mpr
    refine ⟨j, t, ht, ?_⟩
    rw [div_le_iff₀ (hε j)]
    simpa only [abs_mul, abs_of_pos (hε j), mul_comm] using h
  calc
    μ.real (rawTube B ε H b)ᶜ ≤ μ.real (⋃ j, bad j) := measureReal_mono hs
    _ ≤ ∑ j, μ.real (bad j) := measureReal_iUnion_fintype_le bad
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦
      brownian_continuous_absolute (hB j) H hH (b / ε j) (div_pos hb (hε j))

/-- Uniform maximum-amplitude form of the same bill. -/
theorem finite_tube_failure_uniform (B : J → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) μ) (ε : J → ℝ) (hε : ∀ j, 0 < ε j)
    (e : ℝ) (he : 0 < e) (hmax : ∀ j, ε j ≤ e)
    (H : ℝ≥0) (hH : 0 < H) (b : ℝ) (hb : 0 < b) :
    μ.real (rawTube B ε H b)ᶜ ≤
      2 * Fintype.card J * Real.exp (-b ^ 2 / (2 * e ^ 2 * (H : ℝ))) := by
  have hle (j : J) :
      2 * Real.exp (-(b / ε j) ^ 2 / (2 * (H : ℝ))) ≤
        2 * Real.exp (-b ^ 2 / (2 * e ^ 2 * (H : ℝ))) := by
    have hs : b / e ≤ b / ε j := div_le_div_of_nonneg_left hb.le (hε j) (hmax j)
    have hs2 : (b / e) ^ 2 ≤ (b / ε j) ^ 2 :=
      pow_le_pow_left₀ (div_pos hb he).le hs 2
    have hd : 0 < (2 : ℝ) * H := by positivity
    have hh := div_le_div_of_nonneg_right (neg_le_neg hs2) hd.le
    have heq : -(b / e) ^ 2 / (2 * (H : ℝ)) =
        -b ^ 2 / (2 * e ^ 2 * (H : ℝ)) := by ring
    rw [heq] at hh
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (by norm_num)
  calc
    _ ≤ ∑ j, 2 * Real.exp (-(b / ε j) ^ 2 / (2 * (H : ℝ))) :=
      finite_tube_failure B hB ε hε H hH b hb
    _ ≤ ∑ _j : J, 2 * Real.exp (-b ^ 2 / (2 * e ^ 2 * (H : ℝ))) :=
      Finset.sum_le_sum fun j _ ↦ hle j
    _ = _ := by simp; ring

/-- The H=2 four-source pilot's literal 8 exp(-25) failure allowance. -/
theorem one_content_tube_bill (B : Fin 4 → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) μ) (ε : Fin 4 → ℝ)
    (hε : ∀ j, 0 < ε j) (hmax : ∀ j, ε j ≤ 1 / 10000) :
    μ.real (rawTube B ε 2 (1 / 1000))ᶜ ≤ 8 * Real.exp (-25) := by
  convert finite_tube_failure_uniform B hB ε hε (1 / 10000) (by norm_num)
    hmax 2 (by norm_num) (1 / 1000) (by norm_num) using 1
  norm_num

/-- The H=1 ten-source search's literal 20 exp(-50) failure allowance. -/
theorem two_content_tube_bill (B : Fin 10 → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) μ) (ε : Fin 10 → ℝ)
    (hε : ∀ j, 0 < ε j) (hmax : ∀ j, ε j ≤ 1 / 10000) :
    μ.real (rawTube B ε 1 (1 / 1000))ᶜ ≤ 20 * Real.exp (-50) := by
  convert finite_tube_failure_uniform B hB ε hε (1 / 10000) (by norm_num)
    hmax 1 (by norm_num) (1 / 1000) (by norm_num) using 1
  norm_num

end
end MindFormal.CompanionNoisePilot
