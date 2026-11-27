import MindFormal.Example.A695LearningValue.LargeNoiseBase

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ProbabilityTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The allowance uses the complete-state Lipschitz constant on the
reference's compact range, including every relation and value coordinate. -/
def corridorError (winner : Fin 2) (a H : ℝ≥0) (δ dw : ℝ) : ℝ :=
  learningCorridorError (R 1 winner a).data (R 1 winner a).regular H 100
    (noiseReferenceBound winner a H) δ 0 dw 0 0

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Before a release, the already derived earlier records suffice for
zero integrated focus mismatch. The endpoint record is not a premise. -/
theorem prefix_close (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a H : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (noiseData eps heps winner a G hG).Good ω)
    {δ dw : ℝ} (hδ : 0 ≤ δ) (hdw : 0 ≤ dw)
    (hdriver : ∀ t : ℝ≥0, t ≤ H → ‖(actual eps heps winner a G hG ω).driver t‖ ≤ dw)
    (hclose : corridorError winner a H δ dw < δ)
    {b : ℝ≥0} (hb : b ≤ H)
    (hp : ∀ s ∈ Ioo 0 (b : ℝ),
      (actual eps heps winner a G hG ω).pulse s = fun i ↦ if i=winner then 1 else 0) :
    ∀ t ∈ Icc 0 (b : ℝ),
      ‖(actual eps heps winner a G hG ω).state t-(R 1 winner a).state t‖ ≤
        corridorError winner a H δ dw := by
  let D := actual eps heps winner a G hG ω
  let C := compare winner a H
  have hz : C.requiredDriver D.regular = 0 := referenceControl_driver _ _ _
  have hi (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
      D.input t = (ref 1 winner a H).input t := by
    rw [(ResponsivePerturbation.reference_input_mode (R 1 winner a) rfl H t ht).1,
      R_input]
    exact actual_input eps heps winner a G hG ω hg t
  have hcorr := controlled_prefix_corridor D C hb (by norm_num)
    (norm_nonneg _) hδ le_rfl hdw le_rfl le_rfl
    (fun t ↦ (ref 1 winner a H).path.norm_coe_le_norm t)
    (fun t ht ↦ by
      rw [hi t ⟨ht.1,ht.2.trans hb⟩]
      exact ref_input_bound winner a H t ⟨ht.1,ht.2.trans hb⟩)
    (ref_input_bound winner a H)
    (by change ‖(initial winner a).val-(initial winner a).val‖ ≤ 0; simp)
    (fun t ht ↦ by
      have hh : (C.requiredDriver D.regular).IccExtend H.coe_nonneg (t:ℝ) = 0 := by
        rw [hz]
        rfl
      rw [hh,sub_zero]
      exact hdriver t (ht.trans hb))
    (fun t ht ↦ by
      have hh : (∫ s in (0:ℝ)..t,‖D.input s-C.input s‖) = 0 := by
        calc
          _ = ∫ _s in (0:ℝ)..t,(0:ℝ) := by
            apply intervalIntegral.integral_congr_Ioo_of_le ht.1
            intro s hs
            change ‖D.input s-(ref 1 winner a H).input s‖ = 0
            rw [hi s ⟨hs.1.le,hs.2.le.trans (ht.2.trans hb)⟩,sub_self,norm_zero]
          _ = 0 := intervalIntegral.integral_zero
      exact hh.le)
    (fun t ht ↦ by
      have hh : (∫ s in (0:ℝ)..t,‖D.pulse s-C.mode s‖) = 0 := by
        calc
          _ = ∫ _s in (0:ℝ)..t,(0:ℝ) := by
            apply intervalIntegral.integral_congr_Ioo_of_le ht.1
            intro s hs
            change ‖D.pulse s-(ref 1 winner a H).mode s‖ = 0
            rw [(ResponsivePerturbation.reference_input_mode (R 1 winner a) rfl H s
              ⟨hs.1.le,hs.2.le.trans (ht.2.trans hb)⟩).2,
              hp s ⟨hs.1,hs.2.trans_le ht.2⟩]
            have hq : (R 1 winner a).pulse s = fun i ↦ if i=winner then 1 else 0 := by
              funext i
              exact pulse_held 1 winner a ha hzero hs.1.le i
            rw [hq,sub_self,norm_zero]
          _ = 0 := intervalIntegral.integral_zero
      exact hh.le)
    hclose
  intro t ht
  have hh := hcorr t ht
  change ‖D.state t-(ref 1 winner a H).path.IccExtend H.coe_nonneg t‖ ≤ _ at hh
  rw [ResponsivePerturbation.reference_state (R 1 winner a) rfl H t
    ⟨ht.1,ht.2.trans hb⟩] at hh
  exact hh

end
end MindFormal.A695LearningValue.Large
