import MindFormal.Chapters.Ch07Concepts.FeatureWidthPassage
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.FeatureWidth
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

theorem allowance_scale (ν H ε : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    allowance ν χ H ε = χ*allowance ν 1 H ε := by
  have he : 8*variance ν χ H*Real.log (2/ε) = χ^2*(8*variance ν 1 H*Real.log (2/ε)) := by
    unfold variance
    ring
  unfold allowance
  rw [he,Real.sqrt_mul (sq_nonneg χ),Real.sqrt_sq_eq_abs,abs_of_pos hχ]

/-- CC2.3: both deadline implications and the explicit outer borderline
interval, including its exact target/input widths and linear noise scaling.
The possible held concept targets form a subset of the nonnegative targets. -/
def Claim (ν χ H ε start α : ℝ) (F : ℝ → ℝ) : Prop :=
  let b := allowance ν χ H ε
  let d := denominator ν H
  let lo := needed ν start α H-b/d
  let hi := needed ν start α H+b/d
  (∀ target, 0 ≤ target → hi ≤ target → 1-ε ≤ F target) ∧
  (∀ target, 0 ≤ target → target ≤ lo → F target ≤ ε) ∧
  (∀ target, 0 ≤ target → ε < F target → F target < 1-ε → target ∈ Ioo lo hi) ∧
  hi-lo = 2*b/d ∧
  (∀ pool : ℝ, pool*(hi-α)-pool*(lo-α) = 2*pool*b/d) ∧
  b = χ*allowance ν 1 H ε ∧
  2*b/d = χ*(2*allowance ν 1 H ε/d)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- Full named held scalar corner: the constant nonzero noise is the original
Brownian driver, its weighted bracket and both probability tails are derived. -/
theorem full_claim (hB : BrownianFiltration μ ℱ B) {H : ℝ≥0} (hH : 0 < H)
    (ν : ℝ≥0) (hν : 0 < (ν : ℝ)) {χ ε start α : ℝ}
    (hχ : 0 < χ) (hε : 0 < ε) (hε' : ε < 1/2) (hs : 0 ≤ start)
    (w : Ω → C(HorizonTime (H : ℝ),ℝ)) (hw : Measurable w)
    (he : ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ),
      w ω t = χ*(B () ⟨t,t.property.1⟩ ω-B () 0 ω))
    (hclear : allowance ν χ H ε < α-start) :
    Claim ν χ H ε start α (fun target ↦
      μ.real {ω | scalarHit α (scalarOU H.coe_nonneg ν target start (w ω))}) := by
  have hlo := fun target hT ht ↦ passage_upper hB hH ν hν hχ hε hε' hs hT w he hclear
    (target := target) (α := α) ht
  have hhi := fun target hT ht ↦ passage_lower hB hH ν hν hχ hε hε' hs hT w hw he
    (target := target) (α := α) ht
  dsimp only [Claim]
  refine ⟨hhi,hlo,?_,by ring,?_,allowance_scale ν H ε hχ,?_⟩
  · intro target hT hl hu
    exact ⟨lt_of_not_ge (fun ht ↦ (not_le.mpr hl) (hlo target hT ht)),
      lt_of_not_ge (fun ht ↦ (not_le.mpr hu) (hhi target hT ht))⟩
  · intro pool
    ring
  · rw [allowance_scale ν H ε hχ]
    ring

end
end MindFormal.FeatureWidth
