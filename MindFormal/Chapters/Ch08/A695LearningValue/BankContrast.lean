import MindFormal.Chapters.Ch08.A695LearningValue.BankExponential

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure BankContrastSelection (eta tau Kinf : ℝ) (v C D : ℝ → E) (F : E)
    (K : ℝ → ℝ) : Prop where
  integrable : ∀ h : E, inner ℝ h F = 0 → IntegrableOn
    (fun s ↦ inner ℝ h (C s - F) * endogenousResidual tau v C D K s) (Ici 0)
  formula : ∀ h : E, inner ℝ h F = 0 →
    inner ℝ h (selectedBank eta tau Kinf v C D F K) = inner ℝ h (v 0) +
      eta * ∫ s in Ioi (0 : ℝ), inner ℝ h (C s - F) * endogenousResidual tau v C D K s
  nonzero_iff : ∀ h : E, inner ℝ h F = 0 → inner ℝ h (v 0) = 0 →
    (inner ℝ h (selectedBank eta tau Kinf v C D F K) ≠ 0 ↔
      (∫ s in Ioi (0 : ℝ), inner ℝ h (C s - F) * endogenousResidual tau v C D K s) ≠ 0)
  tail : ∀ h : E, inner ℝ h F = 0 → ∀ t ∈ Ici (0 : ℝ),
    |inner ℝ h (v t - selectedBank eta tau Kinf v C D F K)| ≤
      eta * ∫ s in Ioi t, |inner ℝ h (C s - F)| * |endogenousResidual tau v C D K s|

theorem bank_contrast_selection {eta tau Kinf : ℝ} (he : 0 < eta)
    (v C D : ℝ → E) (F : E) (K : ℝ → ℝ)
    (S : BankSettlement eta tau Kinf v C D F K)
    (hv : ∀ H : ℝ, 0 ≤ H → AbsolutelyContinuousOnInterval v 0 H)
    (veq : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → HasDerivAt v
      ((eta * endogenousResidual tau v C D K t) • C t) t) :
    BankContrastSelection eta tau Kinf v C D F K := by
  have hi (h : E) (hh : inner ℝ h F = 0) : IntegrableOn
      (fun s ↦ eta * inner ℝ h (C s - F) * endogenousResidual tau v C D K s) (Ici 0) :=
    endogenous_perpendicular_integrable v C D F h K hh S.defect_integrable
  have hf (h : E) (hh : inner ℝ h F = 0) :
      inner ℝ h (selectedBank eta tau Kinf v C D F K) = inner ℝ h (v 0) +
        ∫ s in Ioi (0 : ℝ), eta * inner ℝ h (C s - F) * endogenousResidual tau v C D K s := by
    have hl := endogenous_perpendicular_limit v C D F h K hh hv veq S.defect_integrable
    exact tendsto_nhds_unique ((innerSL ℝ h).continuous.tendsto _ |>.comp S.limit) hl
  have hformula (h : E) (hh : inner ℝ h F = 0) :
      inner ℝ h (selectedBank eta tau Kinf v C D F K) = inner ℝ h (v 0) +
        eta * ∫ s in Ioi (0 : ℝ), inner ℝ h (C s - F) * endogenousResidual tau v C D K s := by
    rw [hf h hh]
    congr 1
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  refine ⟨?_, hformula, ?_, ?_⟩
  · intro h hh
    have hd := (hi h hh).const_mul eta⁻¹
    apply hd.congr
    exact .of_forall fun s ↦ by
      dsimp only
      field_simp [he.ne']
  · intro h hh h0
    rw [hformula h hh, h0, zero_add]
    constructor
    · intro hn hz
      apply hn
      rw [hz, mul_zero]
    · exact mul_ne_zero he.ne'
  · intro h hh t ht0
    let f := fun s ↦ eta * inner ℝ h (C s - F) * endogenousResidual tau v C D K s
    have hi0 : IntegrableOn f (Ioi 0) := (hi h hh).mono_set Ioi_subset_Ici_self
    have hit := hi0.mono_set (Ioi_subset_Ioi ht0)
    have hsplit := intervalIntegral.integral_interval_add_Ioi hi0 hit
    have hfinite := endogenous_perpendicular_identity ht0 v C D F h K hh (hv t ht0) veq
    have herr : inner ℝ h (v t - selectedBank eta tau Kinf v C D F K) =
        -(∫ s in Ioi t, f s) := by
      rw [inner_sub_right, hfinite, hf h hh, ← hsplit]
      dsimp only [f]
      ring
    rw [herr, abs_neg]
    have hn : |∫ s in Ioi t, f s| ≤ ∫ s in Ioi t, |f s| := abs_integral_le_integral_abs
    calc
      _ ≤ ∫ s in Ioi t, |f s| := hn
      _ = _ := by
        simp only [f, abs_mul, abs_of_pos he, mul_assoc]
        rw [integral_const_mul]

end
end MindFormal.A695LearningValue
