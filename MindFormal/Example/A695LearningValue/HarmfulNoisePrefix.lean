import MindFormal.Example.A695LearningValue.HarmfulNoiseBase

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem prefix_close (eps : ℝ) (heps : 0 < eps) (H : ℝ≥0)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (noiseData eps heps G hG).Good ω)
    {δ dw : ℝ} (hδ : 0 ≤ δ) (hdw : 0 ≤ dw)
    (hdriver : ∀ t : ℝ≥0, t ≤ H → ‖(actual eps heps G hG ω).driver t‖ ≤ dw)
    (hclose : corridorError H δ dw < δ)
    {b : ℝ≥0} (hb : b ≤ H)
    (hp : ∀ s ∈ Ioo 0 (b : ℝ),
      (actual eps heps G hG ω).pulse s = (R 1 fixedPause).pulse s) :
    ∀ t ∈ Icc 0 (b : ℝ),
      ‖(actual eps heps G hG ω).state t-(R 1 fixedPause).state t‖ ≤ corridorError H δ dw := by
  let D := actual eps heps G hG ω
  let C := compare H
  have hz : C.requiredDriver D.regular = 0 := referenceControl_driver _ _ _
  have hi (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
      D.input t = (ref 1 fixedPause H).input t := by
    rw [(ResponsivePerturbation.reference_input_mode (R 1 fixedPause) rfl H t ht).1,R_input]
    exact actual_input eps heps G hG ω hg t
  have hcorr := controlled_prefix_corridor D C hb (by norm_num : (0 : ℝ) ≤ 3)
    (norm_nonneg _) hδ le_rfl hdw le_rfl le_rfl
    (fun t ↦ (ref 1 fixedPause H).path.norm_coe_le_norm t)
    (fun t ht ↦ by
      rw [hi t ⟨ht.1,ht.2.trans hb⟩]
      exact ref_input_bound H t ⟨ht.1,ht.2.trans hb⟩)
    (ref_input_bound H)
    (by change ‖(initial fixedPause).val-(initial fixedPause).val‖ ≤ 0; simp)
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
            change ‖D.input s-(ref 1 fixedPause H).input s‖ = 0
            rw [hi s ⟨hs.1.le,hs.2.le.trans (ht.2.trans hb)⟩,sub_self,norm_zero]
          _ = 0 := intervalIntegral.integral_zero
      exact hh.le)
    (fun t ht ↦ by
      have hh : (∫ s in (0:ℝ)..t,‖D.pulse s-C.mode s‖) = 0 := by
        calc
          _ = ∫ _s in (0:ℝ)..t,(0:ℝ) := by
            apply intervalIntegral.integral_congr_Ioo_of_le ht.1
            intro s hs
            change ‖D.pulse s-(ref 1 fixedPause H).mode s‖ = 0
            rw [(ResponsivePerturbation.reference_input_mode (R 1 fixedPause) rfl H s
              ⟨hs.1.le,hs.2.le.trans (ht.2.trans hb)⟩).2,
              hp s ⟨hs.1,hs.2.trans_le ht.2⟩,sub_self,norm_zero]
          _ = 0 := intervalIntegral.integral_zero
      exact hh.le)
    hclose
  intro t ht
  have hh := hcorr t ht
  change ‖D.state t-(ref 1 fixedPause H).path.IccExtend H.coe_nonneg t‖ ≤ _ at hh
  rw [ResponsivePerturbation.reference_state (R 1 fixedPause) rfl H t ⟨ht.1,ht.2.trans hb⟩] at hh
  exact hh

def scoreLip : ℝ≥0 := Classical.choose (HoldingClock.read_lipschitz (clock fixedPause) choose)

theorem score_lipschitz : LipschitzWith scoreLip (HoldingClock.read (clock fixedPause) choose) :=
  Classical.choose_spec (HoldingClock.read_lipschitz (clock fixedPause) choose)

theorem score_difference (D : PhysicalGlobalData 3 2 Unit Unit)
    (hread : D.reads.attention = (R 1 fixedPause).reads.attention) (t : ℝ) (i : Fin 3) :
    |D.reads.scores true (D.realPath t) i-
      (R 1 fixedPause).reads.scores true ((R 1 fixedPause).realPath t) i| ≤
      scoreLip*‖D.state t-(R 1 fixedPause).state t‖ := by
  have hh := score_lipschitz.dist_le_mul
    (fun b ↦ mindValue (D.state t) i b ()) (fun b ↦ v 1 fixedPause i b t)
  have hd : dist (fun b ↦ mindValue (D.state t) i b ()) (fun b ↦ v 1 fixedPause i b t) ≤
      ‖D.state t-(R 1 fixedPause).state t‖ := by
    apply (dist_pi_le_iff (norm_nonneg _)).mpr
    intro b
    exact norm_le_pi_norm (D.state t-(R 1 fixedPause).state t) (.inr (.inr (.inl (i,b,()))))
  change |D.reads.attention _-(R 1 fixedPause).reads.attention _| ≤ _
  rw [hread]
  exact hh.trans (mul_le_mul_of_nonneg_left hd scoreLip.coe_nonneg)

def recordRadius : ℝ := min (1/(100*((scoreLip : ℝ)+1)))
  (min (chi*(fixedPause : ℝ)^2/16) ((need fixedPause-x 1 fixedPause 1 horizon)/4))

theorem recordRadius_positive : 0 < recordRadius := by
  apply lt_min (by positivity)
  apply lt_min
  · have hp := fixedPause.property.1
    unfold chi
    positivity
  · have hh := second_endpoint_lost 1 fixedPause (by rfl)
    change 0 < (need fixedPause-x 1 fixedPause 1 (3*(fixedPause : ℝ)))/4
    linarith

theorem recordRadius_base : recordRadius ≤ 1/(100*((scoreLip : ℝ)+1)) :=
  min_le_left _ _

theorem recordRadius_small : recordRadius ≤ 1/100 := by
  apply recordRadius_base.trans
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [scoreLip.coe_nonneg]

theorem score_radius_small : (scoreLip : ℝ)*recordRadius ≤ 1/100 := by
  apply (mul_le_mul_of_nonneg_left recordRadius_base scoreLip.coe_nonneg).trans
  rw [mul_one_div]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [scoreLip.coe_nonneg]

theorem retained_radius : recordRadius ≤ chi*(fixedPause : ℝ)^2/16 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem lost_radius : recordRadius ≤ (need fixedPause-x 1 fixedPause 1 horizon)/4 :=
  (min_le_right _ _).trans (min_le_right _ _)

end
end MindFormal.A695LearningValue.Harmful
