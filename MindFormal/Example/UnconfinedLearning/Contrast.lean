import MindFormal.Example.UnconfinedLearning.Primitives
import MindFormal.Tools.LoadedBrownian
set_option linter.style.header false

/-! Algebraic and innovation-law ingredients of ST14. These are coefficient
identities, not an admission certificate or a constructed native solution. -/

namespace MindFormal.UnconfinedLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The source's signed value contrast, with both value coordinates retained. -/
def contrast (s : MindState (Fin 1) 2 Unit Unit) : ℝ :=
  mindValue s 0 0 () - mindValue s 0 1 () / 2

/-- In the complete assembled III drift the two writes are `C δ₁` and
`2 C δ₁`. Their contrast cancels for arbitrary input, attention and state;
this identity removes neither writer from the assembled drift. -/
theorem writer_cancellation (ε : ℝ) (u q : Fin 1 → ℝ)
    (s : MindState (Fin 1) 2 Unit Unit) :
    contrast (assembledDrift (mind ε).drift u q s) = 0 := by
  simp only [contrast, mindValue, assembledDrift, EquationInstance.drift, mind,
    Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- V's score is exactly the specified contrast, with threshold zero. -/
theorem output_eq_contrast (s : MindState (Fin 1) 2 Unit Unit)
    (hx : 0 ≤ mindActivity s 0) :
    reads.output ⟨(mindActivity s 0, mindValue s 0), hx⟩ = contrast s := rfl

/-- Each value has a separate innovation coordinate in the original basis. -/
def valueCoord (b : Fin 2) : Coord := .inr (.inr (.inl (0, b, ())))

/-- The contrast row on the complete independent source basis. -/
def contrastLoading (j : Coord) : ℝ :=
  if j = valueCoord 0 then 1 else if j = valueCoord 1 then -(1 / 2) else 0

theorem contrastLoading_norm : loadNormSq contrastLoading = 5 / 4 := by
  simp [loadNormSq, contrastLoading, valueCoord, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem contrastLoading_sum {Ω : Type*} (B : Coord → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    loadedSum contrastLoading B t ω = B (valueCoord 0) t ω - B (valueCoord 1) t ω / 2 := by
  simp [loadedSum, contrastLoading, valueCoord, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- The normalized contrast of the two value innovations is standard
Brownian on the same space as the complete independent source basis.
These law/independence premises are probability-ground data; constructing
the admitted native run on that ground remains a separate obligation. -/
theorem contrast_brownian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Coord → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j ω ↦ fun t ↦ B j t ω) μ) :
    IsBrownianReal (fun t ω ↦ (Real.sqrt (5 / 4 : ℝ))⁻¹ *
      (B (valueCoord 0) t ω - B (valueCoord 1) t ω / 2)) μ := by
  have ha : 0 < loadNormSq contrastLoading := by rw [contrastLoading_norm]; norm_num
  simpa only [contrastLoading_norm, contrastLoading_sum] using
    loaded_isBrownianReal hB hind contrastLoading ha

/-- The actual constant amplitude matrix has exactly the ST14 contrast row. -/
theorem amplitude_contrast (ε : ℝ) (z : InstanceArguments 1 2 Unit Unit) (j : Coord) :
    (mind ε).amplitude z (valueCoord 0) j -
      (mind ε).amplitude z (valueCoord 1) j / 2 = ε * contrastLoading j := by
  by_cases h0 : j = valueCoord 0
  · subst j
    simp [mind, valueCoord, contrastLoading]
  · by_cases h1 : j = valueCoord 1
    · subst j
      simp [mind, valueCoord, contrastLoading]
      ring
    · simp only [valueCoord] at h0 h1
      simp [mind, valueCoord, contrastLoading, h0, h1]

end
end MindFormal.UnconfinedLearning
