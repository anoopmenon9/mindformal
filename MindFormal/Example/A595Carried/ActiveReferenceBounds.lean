import MindFormal.Example.A595Carried.ActiveReference

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A sharper displacement estimate, after proving that the full solution
never leaves the box. No link or value coordinate is held fixed. -/
theorem reference_displacement {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    ‖referencePath t-initial.val‖≤121/5*t := by
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f:=referencePath) (f':=fun t ↦ field (referencePath t)) (a:=0) (b:=horizon)
    (reference.path.IccExtend horizon.coe_nonneg).continuous.continuousOn
    (fun _ hu ↦ reference_derivative hu)
    (fun _ hu ↦ field_norm _ (reference_box ⟨hu.1,hu.2.le⟩)) t ht
  simpa only [reference_initial,sub_zero] using h

def scoreMap : State →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (.inr (.inl 1))+
    (2:ℝ) • ContinuousLinearMap.proj (.inr (.inr (.inl (1,0,()))))-
    ContinuousLinearMap.proj (.inr (.inr (.inl (1,1,()))))

def referenceScore (t : ℝ) : ℝ := scoreMap (referencePath t)

theorem scoreMap_field (s : State) : scoreMap (field s)=scoreSlope s := by
  norm_num [scoreMap,field,scoreSlope]
  ring

theorem referenceScore_initial : referenceScore 0=1/4 := by
  rw [referenceScore,reference_initial]
  norm_num [scoreMap,initial]

theorem referenceScore_continuous : Continuous referenceScore :=
  scoreMap.continuous.comp (reference.path.IccExtend horizon.coe_nonneg).continuous

theorem referenceScore_derivative {t : ℝ} (ht : t∈Ico 0 (horizon:ℝ)) :
    HasDerivWithinAt referenceScore (scoreSlope (referencePath t)) (Ici t) t := by
  have h := scoreMap.hasFDerivAt.comp_hasDerivWithinAt t (reference_derivative ht)
  rw [scoreMap_field] at h
  convert! h using 1

theorem reference_slope_error {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    |scoreSlope (referencePath t)-gamma|≤363/100000 := by
  have h := score_slope_change _ (reference_box ht) initial.val initial_in_box
  rw [slope_initial] at h
  have hd := reference_displacement ht
  have htH := ht.2
  norm_num [horizon] at htH
  nlinarith

/-- On every subinterval the exact full reference read has slope gamma
up to 0.00363. This proves monotonicity and the cohort margins together. -/
theorem reference_score_increment {s t : ℝ} (hs : 0 ≤ s) (hst : s≤t)
    (ht : t≤horizon) :
    |referenceScore t-referenceScore s-gamma*(t-s)|≤363/100000*(t-s) := by
  have hb := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f:=fun u ↦ referenceScore u-gamma*u)
    (f':=fun u ↦ scoreSlope (referencePath u)-gamma) (a:=s) (b:=t)
    (referenceScore_continuous.sub (continuous_const.mul continuous_id)).continuousOn
    (fun u hu ↦ (referenceScore_derivative ⟨hs.trans hu.1,hu.2.trans_le ht⟩).sub
      (by simpa only [id_eq,mul_one] using
        ((hasDerivAt_id u).const_mul gamma).hasDerivWithinAt))
    (fun u hu ↦ by
      simpa only [Real.norm_eq_abs] using reference_slope_error
        (t:=u) ⟨hs.trans hu.1,hu.2.le.trans ht⟩) t ⟨hst,le_rfl⟩
  rw [Real.norm_eq_abs] at hb
  convert hb using 1
  congr 1
  ring

theorem reference_score_monotone : StrictMonoOn referenceScore (Icc 0 (horizon:ℝ)) := by
  intro s hs t ht hst
  have h := (abs_le.mp (reference_score_increment hs.1 hst.le ht.2)).1
  have hg : (363/100000:ℝ)<gamma := by norm_num [gamma]
  nlinarith

theorem reference_score_bounds {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    1/4+(gamma-363/100000)*t≤referenceScore t ∧
      referenceScore t≤1/4+(gamma+363/100000)*t := by
  have h := abs_le.mp (reference_score_increment (s:=0) le_rfl ht.1 ht.2)
  rw [referenceScore_initial,sub_zero] at h
  constructor <;> nlinarith [h.1,h.2]

end
end MindFormal.A595Carried.Active
