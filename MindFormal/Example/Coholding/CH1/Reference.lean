import MindFormal.Example.Coholding.CH1.JetChecks
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! A reflected arbitrary-forcing reference for the complete CH1 family.
Its forcing is the polynomial velocity. Its complete equation defect is
proved and charged; it is not declared an exact solution of I--III. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def epsilon : ℚ := 1/10^100
theorem epsilon_positive : 0 < epsilon := by norm_num [epsilon]
theorem epsilon_small : epsilon ≤ 1/1000000 := by norm_num [epsilon]
theorem epsilon_admissible : epsilon ≤ 1/100 := by norm_num [epsilon]
def finiteHorizon : ℝ≥0 := shortHorizon epsilon epsilon_positive
theorem horizon_value : (finiteHorizon:ℝ) = 40*(epsilon:ℝ) := rfl
theorem horizon_positive : (0:ℝ) < finiteHorizon := by rw [horizon_value]; norm_num [epsilon]

def rightInput (joint : Bool) (ε : ℝ) : Fin 3 → ℝ := ![ε,if joint then ε else 0,0]
def holdingFocus : Fin 3 → ℝ := ![1,0,0]

theorem window_box (t : HorizonTime (finiteHorizon:ℝ)) :
    (epsilon:ℝ) ∈ Icc (0:ℝ) (1/1000000) ∧ (t:ℝ) ∈ Icc (0:ℝ) (1/25000) := by
  have ht : (t:ℝ) ≤ 40*(epsilon:ℝ) := t.property.2
  refine ⟨by norm_num [epsilon],t.property.1,?_⟩
  exact ht.trans (by norm_num [epsilon])

theorem scaled_time (t : HorizonTime (finiteHorizon:ℝ)) :
    (t:ℝ)/(epsilon:ℝ) ∈ Icc (0:ℝ) 40 := by
  have he : (0:ℝ) < epsilon := by exact_mod_cast epsilon_positive
  exact ⟨div_nonneg t.property.1 he.le,(div_le_iff₀ he).mpr (by exact t.property.2)⟩

def referencePath (joint : Bool) : C(HorizonTime (finiteHorizon:ℝ),State) :=
  ⟨fun t ↦ approximate joint epsilon t,(approximate_continuous joint epsilon).comp continuous_subtype_val⟩

theorem velocity_continuous (joint : Bool) : Continuous (velocity joint epsilon) := by
  apply continuous_pi
  intro c
  unfold velocity
  fun_prop

theorem reference_free_path (joint : Bool) :
    forcingInput finiteHorizon.coe_nonneg (velocity joint epsilon)
      ((velocity_continuous joint).intervalIntegrable _ _) (start joint epsilon).val 0 =
        referencePath joint := by
  ext t c
  have hd (s : ℝ) : HasDerivAt (approximate joint epsilon) (velocity joint epsilon s) s :=
    hasDerivAt_pi.mpr fun j ↦ approximate_derivative joint epsilon s j
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc (0:ℝ) t) ↦ hd s) ((velocity_continuous joint).intervalIntegrable 0 t)
  change ((start joint epsilon).val+(∫ s in (0:ℝ)..t, velocity joint epsilon s)+0) c = _
  rw [hi,←approximate_initial]
  simp [referencePath]

theorem reference_reflection (joint : Bool) :
    productReflection mindFloor (referencePath joint) = referencePath joint := by
  ext t c
  rcases c with ij | (i | (iba | il))
  · rfl
  · have hz : floorRegulator (pathCoordinate (referencePath joint) (.inr (.inl i))) t = 0 := by
      apply le_antisymm
      · apply floorRegulator_le _ _ le_rfl
        intro s _
        have hh := window_box s
        exact neg_nonpos.mpr ((reference_physical joint hh.1 hh.2).1 i)
      · exact (floorReflection_nonnegative _ _).1
    change approximate joint epsilon t (.inr (.inl i))+
      floorRegulator (pathCoordinate (referencePath joint) (.inr (.inl i))) t = _
    rw [hz,add_zero]
    rfl
  · rfl
  · rfl

def reference (joint : Bool) : ResidualReference 3 2 Unit Unit finiteHorizon where
  start := start joint epsilon
  forcing := velocity joint epsilon
  integrable := (velocity_continuous joint).intervalIntegrable _ _
  path := referencePath joint
  equation := by rw [reflectedForcing,reference_free_path,reference_reflection]

theorem reference_norm_bound (joint : Bool) (t : HorizonTime (finiteHorizon:ℝ)) :
    ‖(reference joint).path t‖ ≤ 1/5 := by
  have hh := window_box t
  have he : (epsilon:ℝ) ≠ 0 := by exact_mod_cast epsilon_positive.ne'
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5)).mpr
  intro c
  have hc := approximate_enclosure_check joint c
  have hm := RExpr.abs_le_mag ((RExpr.bound_sound QuadraticJet.box (approximateE joint c) hc.1).1
    _ (scaled_in_box hh.1 (scaled_time t)))
  rw [eval_approximateE,mul_div_cancel₀ _ he] at hm
  have hsize : (((approximateE joint c).bound QuadraticJet.box).mag:ℝ) ≤ ((1/5:ℚ):ℝ) :=
    Rat.cast_le.mpr hc.2
  norm_num at hsize
  exact hm.trans hsize

theorem eval_defect (joint : Bool) (c : Coord) (ε s : ℝ) :
    (defectE joint c).eval ![ε,s] =
      explicitDrift ε (rightInput joint ε) holdingFocus (approximate joint ε (ε*s)) c-
        velocity joint ε (ε*s) c := by
  simp only [defectE,RExpr.eval_sub,eval_driftE,eval_velocityE,RExpr.eval,
    eval_approximateE]
  have hu : (fun i ↦ (rightInputE joint i).eval ![ε,s]) = rightInput joint ε := by
    funext i
    fin_cases i <;> cases joint <;> norm_num [rightInputE,rightInput,RExpr.eval]
  have hq : (fun i ↦ (focusE i).eval ![ε,s]) = holdingFocus := by
    funext i
    fin_cases i <;> norm_num [focusE,holdingFocus,RExpr.eval]
  rw [hu,hq]
  rfl

theorem complete_reference_defect (joint : Bool) (e : ℝ) (t : HorizonTime (finiteHorizon:ℝ)) :
    ‖assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
      (rightInput joint epsilon) holdingFocus ((reference joint).path t)-(reference joint).forcing t‖ ≤
        (10:ℝ)^25*(epsilon:ℝ)^2 := by
  have hh := window_box t
  have he : (epsilon:ℝ) ≠ 0 := by exact_mod_cast epsilon_positive.ne'
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ (10:ℝ)^25*(epsilon:ℝ)^2)).mpr
  intro c
  change |assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
    (rightInput joint epsilon) holdingFocus (approximate joint epsilon t) c-velocity joint epsilon t c| ≤ _
  rw [explicit_drift _ _ _ _ _ _ _ _ (reference_physical joint hh.1 hh.2)]
  have hb := defect_bound joint hh.1 (scaled_time t) c
  rw [eval_defect,mul_div_cancel₀ _ he] at hb
  exact hb

end
end MindFormal.CoholdingCH1
