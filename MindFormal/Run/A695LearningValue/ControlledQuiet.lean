import MindFormal.Run.A695LearningValue.ControlledPast

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Positive original-source support for a constructed complete path with
strictly negative guards. Both empty native records and the zero focus
pulse follow from the corridor, with no native success premise. All
physical drifts and D4 remain in the required control. -/
theorem admitted_controlled_quiet_positive (E : AdmittedExperiment Ω N n T Λ J)
    (H : ℝ≥0)
    (R : ControlledPath E.data.toPhysicalNoiseData.data H)
    (control : J → ℝ≥0 → ℝ) (hc : ∀ j, Continuous (control j))
    (hz : ∀ j, control j 0 = 0)
    (loaded : ∀ t : ℝ≥0, ∀ ht : t ≤ H, ∀ c,
      R.requiredDriver E.data.toPhysicalNoiseData.regular ⟨t,t.coe_nonneg,ht⟩ c =
        ∑ j, E.constant.matrix c j * control j t)
    {U B δ : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hδ : 0 < δ)
    (href : ∀ t, ‖R.path t‖ ≤ B)
    (hinput : ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U)
    (start : ∀ ω, (E.start.state ω).val = R.start.val)
    (world : ∀ ω, E.data.toPhysicalNoiseData.Good ω →
      ∀ t ∈ Icc 0 (H : ℝ), (E.data.toPhysicalNoiseData.globalData ω).input t = R.input t)
    (mode : ∀ t ∈ Ico 0 (H : ℝ), R.mode t = heldMode none)
    (margins : ∀ t ∈ Icc 0 (H : ℝ), ∀ y : PhysicalState N n T Λ,
      ‖y.val - R.path.IccExtend H.coe_nonneg t‖ ≤ δ →
      ∀ c i, E.mind.reads.guards c y i < 0) :
    ∃ good : Set Ω, MeasurableSet good ∧
      MeasurableSet[E.ground.filtration H] good ∧ 0 < E.ground.μ good ∧
      ∀ ω ∈ good,
        E.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc 0 (H : ℝ),
          ‖(E.data.toPhysicalNoiseData.globalData ω).state t -
            R.path.IccExtend H.coe_nonneg t‖ ≤ δ / 2 ∧
          (E.data.toPhysicalNoiseData.globalData ω).input t = R.input t ∧
          (E.data.toPhysicalNoiseData.globalData ω).pulse t = heldMode none) ∧
        ∀ c m, (((E.data.toPhysicalNoiseData.globalData ω).native H c).search m).event =
          none := by
  let S := E.data.toPhysicalNoiseData
  let K : ℝ := fullBoxLipschitz S.data S.regular U (B + δ)
  let A := Real.exp (2 * K * H)
  let dw := δ / (4 * A)
  let L := ∑ c, ∑ k, |E.constant.matrix c k|
  let b := dw / (L + 1)
  have hA : 0 < A := Real.exp_pos _
  have hdw : 0 < dw := div_pos hδ (by positivity)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hb : 0 < b := div_pos hdw (by positivity)
  have hrow (c) : (∑ k, |E.constant.matrix c k|) ≤ L :=
    Finset.single_le_sum (f := fun c ↦ ∑ k, |E.constant.matrix c k|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)
  have hallow : L * b ≤ dw := by
    have h := mul_le_mul_of_nonneg_right (show L ≤ L + 1 by linarith) hb.le
    dsimp only [b] at h ⊢
    have he : (L + 1) * (dw / (L + 1)) = dw := by field_simp
    linarith
  have herr : learningCorridorError S.data S.regular H U B δ 0 dw 0 0 = δ / 2 := by
    dsimp only [learningCorridorError,K,A,dw]
    field_simp
    ring
  have hclose : learningCorridorError S.data S.regular H U B δ 0 dw 0 0 < δ := by
    rw [herr]
    linarith
  let good := {ω | S.Good ω ∧ ∀ t ≤ H, ∀ c,
    |(E.data.toPhysicalNoiseData.globalData ω).driver t c -
      (∑ k, E.constant.matrix c k * control k t)| ≤
      (∑ k, |E.constant.matrix c k|) * b}
  refine ⟨good,admitted_control_tube_measurable E H control hc hb.le,
    admitted_control_tube_past_measurable E H control hc hb.le,
    admitted_control_tube E H control hc hz hb,?_⟩
  intro ω hω
  let G := E.data.toPhysicalNoiseData.globalData ω
  have hw := hω.1
  have hu := world ω hw
  have hdriver (t : ℝ≥0) (ht : t ≤ H) :
      ‖G.driver t - (R.requiredDriver G.regular).IccExtend H.coe_nonneg (t : ℝ)‖ ≤ dw := by
    rw [show (R.requiredDriver G.regular).IccExtend H.coe_nonneg (t : ℝ) =
      R.requiredDriver G.regular ⟨t,t.coe_nonneg,ht⟩ from
        Set.IccExtend_val H.coe_nonneg (R.requiredDriver G.regular) ⟨t,t.coe_nonneg,ht⟩]
    apply (pi_norm_le_iff_of_nonneg hdw.le).mpr
    intro c
    change |G.driver t c - R.requiredDriver G.regular ⟨t,t.coe_nonneg,ht⟩ c| ≤ dw
    rw [loaded t ht c]
    exact (hω.2 t ht c).trans ((mul_le_mul_of_nonneg_right (hrow c) hb.le).trans hallow)
  have hs : ‖G.start.val - R.start.val‖ ≤ 0 := by
    change ‖(E.start.state ω).val - R.start.val‖ ≤ 0
    rw [start ω,sub_self,norm_zero]
  have hcorr (a : ℝ≥0) (ha : a ≤ H)
      (hpulse : ∀ s ∈ Ico 0 (a : ℝ), G.pulse s = heldMode none) :
      ∀ t ∈ Icc 0 (a : ℝ), ‖G.state t - R.path.IccExtend H.coe_nonneg t‖ ≤ δ / 2 := by
    have haH : (a : ℝ) ≤ H := by exact_mod_cast ha
    have h := controlled_prefix_corridor G R ha
      (U := U) (B := B) (C := δ) (d0 := 0) (dw := dw) (Δu := 0) (Δq := 0)
      hU hB hδ.le le_rfl hdw.le le_rfl le_rfl
      href (fun t ht ↦ by
        change ‖(E.data.toPhysicalNoiseData.globalData ω).input t‖ ≤ U
        rw [hu t ⟨ht.1,ht.2.trans haH⟩]
        exact hinput t ⟨ht.1,ht.2.trans haH⟩) hinput hs
      (fun t ht ↦ hdriver t (ht.trans ha))
      (fun t ht ↦ by
        have he : (∫ s in (0 : ℝ)..t, ‖G.input s - R.input s‖) =
            ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le ht.1
          intro s hs
          change ‖(E.data.toPhysicalNoiseData.globalData ω).input s - R.input s‖ = 0
          rw [hu s ⟨hs.1.le,((hs.2.le.trans ht.2).trans haH)⟩,sub_self,norm_zero]
        rw [he,intervalIntegral.integral_zero])
      (fun t ht ↦ by
        have he : (∫ s in (0 : ℝ)..t, ‖G.pulse s - R.mode s‖) =
            ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le ht.1
          intro s hs
          dsimp only
          rw [hpulse s ⟨hs.1.le,hs.2.trans_le ht.2⟩,
            mode s ⟨hs.1.le,(hs.2.trans_le ht.2).trans_le haH⟩,sub_self,norm_zero]
        rw [he,intervalIntegral.integral_zero]) hclose
    rw [← herr]
    exact h
  have hstate := controlled_held_focus G R none hcorr (fun t ht y hc i ↦ by
    have hmi := margins t ht y (hc.trans (by linarith)) true i
    change (0 ≤ E.mind.reads.guards true y i ↔ none = some i)
    simp only [reduceCtorEq, iff_false]
    exact not_le_of_gt hmi)
  refine ⟨hw,fun t ht ↦ ⟨(hstate t ht).1,hu t ht,(hstate t ht).2⟩,?_⟩
  intro c
  apply native_schedule_quiet (G.native H c)
  intro t ht _ i
  exact margins t ht (G.realPath t) ((hstate t ht).1.trans (by linarith)) c i

end
end MindFormal.A695LearningValue
