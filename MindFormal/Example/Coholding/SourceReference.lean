import MindFormal.Example.Coholding.SourceDrift
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: construct an honest reflected arbitrary-forcing reference and
prove the complete uniform drift residual. No trajectory certificate is input. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def horizon (ε : ℚ) (hε : 0 ≤ ε) : ℝ≥0 :=
  ⟨40*(ε : ℝ),by exact_mod_cast mul_nonneg (by norm_num : (0 : ℚ) ≤ 40) hε⟩

theorem window_box {ε : ℚ} (hε : 0 ≤ ε) (he : ε ≤ 1/1000000)
    (t : HorizonTime (horizon ε hε : ℝ)) :
    (ε : ℝ) ∈ Icc (0 : ℝ) (1/1000000) ∧
    (t : ℝ) ∈ Icc (0 : ℝ) (1/25000) := by
  have he0 : (0 : ℝ) ≤ ε := by exact_mod_cast hε
  have he1 : (ε : ℝ) ≤ ((1/1000000 : ℚ) : ℝ) := by exact_mod_cast he
  norm_num at he1
  have ht := t.property.2
  change (t : ℝ) ≤ 40*(ε : ℝ) at ht
  exact ⟨⟨he0,he1⟩,⟨t.property.1,by linarith⟩⟩

def referencePath (joint : Bool) (ε : ℚ) (hε : 0 ≤ ε) :
    C(HorizonTime (horizon ε hε : ℝ),State) :=
  ⟨fun t ↦ approximate joint ε t,(approximate_continuous joint ε).comp continuous_subtype_val⟩

theorem velocity_continuous (joint : Bool) (ε : ℝ) : Continuous (velocity joint ε) := by
  apply continuous_pi
  intro c
  unfold velocity
  fun_prop

theorem reference_free_path (joint : Bool) (ε : ℚ) (hε : 0 ≤ ε) :
    forcingInput (horizon ε hε).coe_nonneg (velocity joint ε)
      ((velocity_continuous joint ε).intervalIntegrable _ _) (start joint ε).val 0 =
        referencePath joint ε hε := by
  ext t c
  have hd (s : ℝ) : HasDerivAt (approximate joint ε) (velocity joint ε s) s :=
    hasDerivAt_pi.mpr fun j ↦ approximate_derivative joint ε s j
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc (0 : ℝ) t) ↦ hd s)
    ((velocity_continuous joint ε).intervalIntegrable 0 t)
  change ((start joint ε).val+(∫ s in (0 : ℝ)..t, velocity joint ε s)+0) c = _
  rw [hi,←approximate_initial]
  simp [referencePath]

theorem reference_reflection (joint : Bool) (ε : ℚ) (hε : 0 ≤ ε)
    (he : ε ≤ 1/1000000) :
    productReflection mindFloor (referencePath joint ε hε) = referencePath joint ε hε := by
  ext t c
  rcases c with ij | (i | (iba | il))
  · rfl
  · have hz : floorRegulator (pathCoordinate (referencePath joint ε hε) (.inr (.inl i))) t = 0 := by
      apply le_antisymm
      · apply floorRegulator_le _ _ le_rfl
        intro s _
        have hh := window_box hε he s
        exact neg_nonpos.mpr (coordinate_bounds joint hh.1 hh.2 (.inr (.inl i))).1
      · exact (floorReflection_nonnegative _ _).1
    change approximate joint ε t (.inr (.inl i))+
      floorRegulator (pathCoordinate (referencePath joint ε hε) (.inr (.inl i))) t = _
    rw [hz,add_zero]
    rfl
  · rfl
  · rfl

/-- The reference's forcing is its proved quadratic velocity. Its complete
mind-drift mismatch is an output bound below, not an exact-equation field. -/
def reference (joint : Bool) (ε : ℚ) (hε : 0 ≤ ε) (he : ε ≤ 1/1000000) :
    ResidualReference 3 1 Unit Unit (horizon ε hε) where
  start := start joint ε
  forcing := velocity joint ε
  integrable := (velocity_continuous joint ε).intervalIntegrable _ _
  path := referencePath joint ε hε
  equation := by rw [reflectedForcing,reference_free_path,reference_reflection joint ε hε he]

theorem full_drift_residual_bound (joint : Bool) (ε : ℚ) (hε : 0 < ε)
    (he : ε ≤ 1/1000000) (e : ℝ) (q : Fin 3 → ℝ)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (t : HorizonTime (horizon ε hε.le : ℝ)) :
    ‖assembledDrift (mind joint ε hε (by linarith) e).drift
      (sourceInput joint ε) q ((reference joint ε hε.le he).path t)-
        (reference joint ε hε.le he).forcing t‖ ≤ 1000000*(ε : ℝ)^2 := by
  have hh := window_box hε.le he t
  have hep : (0 : ℝ) < ε := by exact_mod_cast hε
  have htime : (t : ℝ) ≤ 40*(ε : ℝ) := t.property.2
  have hs : (t : ℝ)/(ε : ℝ) ∈ Icc (0 : ℝ) 40 :=
    ⟨div_nonneg t.property.1 hep.le,(div_le_iff₀ hep).mpr (by linarith)⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 1000000*(ε : ℝ)^2)).mpr
  intro c
  rw [Real.norm_eq_abs]
  change |assembledDrift (mind joint ε hε (by linarith) e).drift
    (sourceInput joint ε) q (approximate joint ε t) c-velocity joint ε t c| ≤ _
  rw [explicit_drift joint ε hε (by linarith) e q _ (reference_physical joint hh.1 hh.2),abs_sub_comm,
    residual_identity joint hh.1 hh.2 q hq,abs_div]
  have hd := residual_denominator_ge_one joint hh.1 hh.2 q hq c
  rw [abs_of_nonneg (by linarith : 0 ≤ residualDenominator joint ε t q c)]
  have hn := residual_numerator_bound joint hh.1.1 hh.1.2 hs q hq c
  rw [mul_div_cancel₀ _ hep.ne'] at hn
  exact (div_le_self (abs_nonneg _) hd).trans hn

end
end MindFormal.CoholdingSource
