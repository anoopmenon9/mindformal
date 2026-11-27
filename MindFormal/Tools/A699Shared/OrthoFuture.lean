import MindFormal.Tools.A699Shared.OrthonormalRows
import MindFormal.Tools.A699Shared.RowVectorConditional
import Mathlib.Probability.Independence.BoundedContinuousFunction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq

variable {Ω J I : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Orthonormal adapted original rows have their whole joint future
independent of the full original past. The proof tests arbitrary entering
events and all finite collections of future times. It does not replace
the original filtration by the innovation's smaller natural filtration. -/
theorem orthonormal_future_independent (hB : BrownianFiltration μ ℱ B)
    (W : I → ℝ≥0 → Ω → ℝ) (ha : ∀ i, StronglyAdapted ℱ (W i))
    (hr : ∀ T : ℝ≥0, ∃ f : I → OriginalRow ℱ μ T J,
      (∀ i k, rowCovDensity (f i) (f k) =ᵐ[predMeasure ℱ μ T]
        fun _ ↦ if i = k then 1 else 0) ∧
      ∀ i t, t ≤ T → W i t =ᵐ[μ] rowCont hB T (f i) t) (s : ℝ≥0) :
    Indep (ℱ s) (MeasurableSpace.comap
      (fun ω (p : I × ℝ≥0) ↦ W p.1 (s + p.2) ω - W p.1 s ω) inferInstance) μ := by
  have hm (i : I) (t : ℝ≥0) : Measurable (W i t) :=
    (ha i t).measurable.mono (ℱ.le t) le_rfl
  apply indep_comap_process_of_bcf (X := fun (p : I × ℝ≥0) ω ↦
    W p.1 (s + p.2) ω - W p.1 s ω) (ℱ.le s)
    (fun p ↦ ((hm p.1 (s + p.2)).sub (hm p.1 s)).aemeasurable)
  intro A hA S F
  by_cases hpos : μ A = 0
  · simp [Measure.restrict_eq_zero.mpr hpos, measureReal_def, hpos]
  let := cond_isProbabilityMeasure hpos
  let T := s + S.sup (fun p ↦ p.2)
  have hsT : s ≤ T := le_add_of_nonneg_right bot_le
  obtain ⟨f, hf, he⟩ := hr T
  let t : S → ℝ≥0 := fun p ↦ s + p.1.2
  have ht (p : S) : t p ≤ T := add_le_add le_rfl
    (Finset.le_sup (f := fun p : I × ℝ≥0 ↦ p.2) p.property)
  have hst (p : S) : s ≤ t p := le_add_of_nonneg_right bot_le
  let g : S → OriginalRow ℱ μ T J := fun p ↦ cutRow T (t p) (f p.1.1)
  let C : S → S → ℝ := fun p q ↦ (min (t p) (t q) : ℝ≥0) *
    if p.1.1 = q.1.1 then 1 else 0
  let D : S → S → ℝ := fun p q ↦ (s : ℝ) * if p.1.1 = q.1.1 then 1 else 0
  have hc (p q : S) : rowCovPath (g p) (g q) T =ᵐ[μ] fun _ ↦ C p q := by
    filter_upwards [orthonormal_cut_cross f hf p.1.1 q.1.1 (t p) (t q)] with ω hω
    change rowCovPath (cutRow T (t p) (f p.1.1)) (cutRow T (t q) (f q.1.1)) T ω = _
    rw [hω T, min_eq_right ((min_le_left _ _).trans (ht p)),
      min_eq_left ((min_le_left _ _).trans (ht p))]
  have hd (p q : S) : rowCovPath (g p) (g q) s =ᵐ[μ] fun _ ↦ D p q := by
    filter_upwards [orthonormal_cut_cross f hf p.1.1 q.1.1 (t p) (t q)] with ω hω
    change rowCovPath (cutRow T (t p) (f p.1.1)) (cutRow T (t q) (f q.1.1)) s ω = _
    rw [hω s, min_eq_left (le_min (hst p) (hst q)), min_eq_left hsT]
  have hb (p : S) (j : J) : ∀ᵐ z ∂predMeasure ℱ μ T, |g p j z| ≤ 1 :=
    cutRow_bound (f p.1.1) zero_le_one (unit_row_bound _ (orthonormal_unit f hf p.1.1)) (t p) j
  let X := fun ω (p : S) ↦ W p.1.1 (s + p.1.2) ω - W p.1.1 s ω
  have hx : (fun ω p ↦ rowCont hB T (g p) T ω - rowCont hB T (g p) s ω) =ᵐ[μ] X := by
    filter_upwards [ae_all_iff.mpr (fun p : S ↦ rowCont_cutRow hB T (t p) (f p.1.1) T),
      ae_all_iff.mpr (fun p : S ↦ rowCont_cutRow hB T (t p) (f p.1.1) s),
      ae_all_iff.mpr (fun p : S ↦ he p.1.1 (t p) (ht p)),
      ae_all_iff.mpr (fun p : S ↦ he p.1.1 s hsT)] with ω hT hs hv hw
    funext p
    dsimp only [X, g]
    rw [hT p, hs p, min_eq_right (ht p), min_eq_left (hst p), ← hv p, ← hw p]
  have hxa : (fun ω p ↦ rowCont hB T (g p) T ω - rowCont hB T (g p) s ω) =ᵐ[μ[|A]] X :=
    (cond_absolutelyContinuous (μ := μ) (s := A)).ae_le hx
  have hid := row_vector_increment_conditional hB hsT g 1 zero_le_one hb C D hc hd hA hpos
  have hi := (IdentDistrib.of_ae_eq hid.aemeasurable_fst hxa).symm.trans
    (hid.trans (IdentDistrib.of_ae_eq hid.aemeasurable_snd hx))
  have hfi := (hi.comp F.continuous.measurable).integral_eq
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hfi
  have hp : μ.real A ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hpos, measure_ne_top _ _⟩
  change (μ.real A)⁻¹ * (∫ ω in A, F (X ω) ∂μ) = ∫ ω, F (X ω) ∂μ at hfi
  change (∫ ω in A, F (X ω) ∂μ) = μ.real A * ∫ ω, F (X ω) ∂μ
  calc
    _ = μ.real A * ((μ.real A)⁻¹ * ∫ ω in A, F (X ω) ∂μ) := by
      rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
    _ = _ := by rw [hfi]

end
end MindFormal.A699Shared
