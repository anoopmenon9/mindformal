import MindFormal.Tools.A881NativeLaw.ResponseBlocks
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic
set_option linter.style.header false

namespace MindFormal.A881NativeLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem criterionFinished_measurable (𝒢 : Filtration ℕ mΩ) (C : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (width k : ℕ) :
    MeasurableSet[𝒢 k] (criterionFinished C width k) := by
  have he : criterionFinished C width k =
      ⋃ r : ℕ, ⋃ (_ : r ≤ k), ⋃ (_ : width ≤ r),
        ⋂ j : Fin width, C (r - width + j.val) := by
    ext ω
    simp [criterionFinished, and_left_comm]
  rw [he]
  refine MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun hr ↦
    MeasurableSet.iUnion fun hw ↦ MeasurableSet.iInter fun j ↦ ?_
  exact (𝒢.mono (by have := j.isLt; omega)) _ (hC _)

/-- Uniform conditional one-step margins while the criterion is
unresolved imply a block completion chance of at least `p^width`.
The criterion retains every earlier partial streak and every earlier
completion; no state or response history is reset at a block boundary. -/
theorem criterion_block_probability (𝒢 : Filtration ℕ mΩ) (C : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (width : ℕ)
    (p : ℝ≥0∞) (hp : p ≤ 1)
    (hstep : ∀ k S, MeasurableSet[𝒢 k] S →
      S ⊆ (criterionFinished C width k)ᶜ → p * μ S ≤ μ (S ∩ C k))
    (start : ℕ) (S : Set Ω) (hS : MeasurableSet[𝒢 start] S) :
    p ^ width * μ S ≤ μ (S ∩ criterionFinished C width (start + width)) := by
  let F := criterionFinished C width
  let D := fun k ↦ F k ∪ C k
  have hF (k : ℕ) : MeasurableSet[𝒢 k] (F k) := criterionFinished_measurable 𝒢 C hC width k
  have hD (k : ℕ) : MeasurableSet[𝒢 (k + 1)] (D k) :=
    ((𝒢.mono (Nat.le_succ k)) _ (hF k)).union (hC k)
  have hnext (k : ℕ) (S : Set Ω) (hS : MeasurableSet[𝒢 k] S) :
      p * μ S ≤ μ (S ∩ D k) := by
    exact completed_or_response_probability (F k) (C k) S
      ((𝒢.le k) _ (hF k)) ((𝒢.le k) _ hS) p hp
      (hstep k (S \ F k) (hS.diff (hF k)) (fun _ h ↦ h.2))
  have hsub : responsePrefix D start width ⊆ F (start + width) := by
    intro ω hω
    by_contra hn
    apply hn
    refine ⟨start + width, le_rfl, by omega, fun j ↦ ?_⟩
    rcases hω j.val j.isLt with hf | hc
    · exact False.elim (hn ((criterionFinished_mono C width (by have := j.isLt; omega)) hf))
    · simpa only [Nat.add_sub_cancel] using hc
  exact (responsePrefix_probability 𝒢 D hD p hnext start width S hS).trans
    (measure_mono (inter_subset_inter_right _ hsub))

theorem criterion_survival_step [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (width : ℕ)
    (p : ℝ≥0) (hp : p ≤ 1)
    (hstep : ∀ k S, MeasurableSet[𝒢 k] S →
      S ⊆ (criterionFinished C width k)ᶜ → (p : ℝ≥0∞) * μ S ≤ μ (S ∩ C k))
    (start : ℕ) :
    μ.real (criterionFinished C width (start + width))ᶜ ≤
      (1 - (p : ℝ) ^ width) * μ.real (criterionFinished C width start)ᶜ := by
  let F := criterionFinished C width
  let S := (F start)ᶜ
  have hF (k : ℕ) : MeasurableSet[𝒢 k] (F k) := criterionFinished_measurable 𝒢 C hC width k
  have hblock := criterion_block_probability 𝒢 C hC width (p : ℝ≥0∞)
    (by exact_mod_cast hp) hstep start S (hF start).compl
  have hb := ENNReal.toReal_mono (measure_ne_top μ _) hblock
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at hb
  have he : S \ F (start + width) = (F (start + width))ᶜ := by
    ext ω
    constructor
    · exact fun h ↦ h.2
    · intro h
      exact ⟨fun hs ↦ h ((criterionFinished_mono C width (by omega)) hs), h⟩
  have hd := measureReal_inter_add_sdiff (μ := μ) (s := S)
    ((𝒢.le (start + width)) _ (hF (start + width)))
  rw [he] at hd
  change (p : ℝ) ^ width * μ.real S ≤ μ.real (S ∩ F (start + width)) at hb
  change μ.real (F (start + width))ᶜ ≤ (1 - (p : ℝ) ^ width) * μ.real S
  linarith

/-- Iterative conditioning gives the geometric unresolved-criterion
tail. This has been derived from one-step margins, not supplied as a
block or stopping-tail premise. -/
theorem criterion_survival_geometric [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (width : ℕ)
    (p : ℝ≥0) (hp : p ≤ 1)
    (hstep : ∀ k S, MeasurableSet[𝒢 k] S →
      S ⊆ (criterionFinished C width k)ᶜ → (p : ℝ≥0∞) * μ S ≤ μ (S ∩ C k))
    (m : ℕ) :
    μ.real (criterionFinished C width (width * m))ᶜ ≤ (1 - (p : ℝ) ^ width) ^ m := by
  have hr : 0 ≤ 1 - (p : ℝ) ^ width := sub_nonneg.mpr
    (pow_le_one₀ p.coe_nonneg (show (p : ℝ) ≤ 1 from hp))
  induction m with
  | zero => simpa only [Nat.mul_zero, pow_zero] using measureReal_le_one
  | succ m ih =>
    calc
      _ ≤ (1 - (p : ℝ) ^ width) * μ.real (criterionFinished C width (width * m))ᶜ := by
        simpa only [Nat.mul_succ] using criterion_survival_step 𝒢 C hC width p hp hstep (width * m)
      _ ≤ (1 - (p : ℝ) ^ width) * (1 - (p : ℝ) ^ width) ^ m := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by rw [pow_succ]; ring

end
end MindFormal.A881NativeLaw
