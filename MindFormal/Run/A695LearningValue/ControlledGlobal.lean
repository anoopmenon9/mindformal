import MindFormal.Run.A695LearningValue.ControlledRecords
import MindFormal.Run.ChapterBundles
import MindFormal.Tools.BrownianTubeSupport

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The finite original Brownian family gives positive translated tube
mass for the single global constant-loading run on every finite horizon. -/
theorem admitted_control_tube (E : AdmittedExperiment Ω N n T Λ J)
    (H : ℝ≥0) (control : J → ℝ≥0 → ℝ) (hc : ∀ j, Continuous (control j))
    (hz : ∀ j, control j 0 = 0) {b : ℝ} (hb : 0 < b) :
    0 < E.ground.μ {ω | E.data.toPhysicalNoiseData.Good ω ∧
      ∀ t ≤ H, ∀ c,
        |(E.data.toPhysicalNoiseData.globalData ω).driver t c -
          (∑ j, E.constant.matrix c j * control j t)| ≤
            (∑ j, |E.constant.matrix c j|) * b} := by
  let S := E.data.toPhysicalNoiseData
  have hp := BrownianTube.joint_brownian_translatedTube
    E.ground.isBrownian E.ground.joint_independent control hc hz H
      (fun _ ↦ b) (fun _ ↦ hb)
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [physicalBrownian_good_ae S] with ω hg hω
  refine ⟨hg,fun t ht c ↦ ?_⟩
  have hd : (S.globalData ω).driver t c = S.driver.path t ω c := by
    simp only [PhysicalNoiseData.globalData,dite_eq_left hg,ContinuousMap.coe_mk]
  rw [hd]
  change |(∑ j, E.constant.matrix c j * E.ground.brownian j t ω) -
    (∑ j, E.constant.matrix c j * control j t)| ≤ _
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  calc
    _ ≤ ∑ j, |E.constant.matrix c j * E.ground.brownian j t ω -
        E.constant.matrix c j * control j t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |E.constant.matrix c j| * b := Finset.sum_le_sum fun j _ ↦ by
      rw [← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (hω j t ht).le (abs_nonneg _)

/-- Uniform loaded tubes are measurable; the construction event is
measurable at time zero on the completed original filtration. -/
theorem admitted_control_tube_measurable (E : AdmittedExperiment Ω N n T Λ J)
    (H : ℝ≥0) (control : J → ℝ≥0 → ℝ) (hc : ∀ j, Continuous (control j))
    {b : ℝ} (hb : 0 ≤ b) :
    MeasurableSet {ω | E.data.toPhysicalNoiseData.Good ω ∧
      ∀ t ≤ H, ∀ c,
        |(E.data.toPhysicalNoiseData.globalData ω).driver t c -
          (∑ j, E.constant.matrix c j * control j t)| ≤
            (∑ j, |E.constant.matrix c j|) * b} := by
  classical
  let S := E.data.toPhysicalNoiseData
  have hgood : MeasurableSet {ω | S.Good ω} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  have hm (t : ℝ≥0) (c : CoordinateIndex (Fin N) n T Λ) :
      Measurable (fun ω ↦ (S.globalData ω).driver t c) := by
    have he : (fun ω ↦ (S.globalData ω).driver t c) =
        (fun ω ↦ if S.Good ω then S.driver.path t ω c else 0) := by
      funext ω
      dsimp [PhysicalNoiseData.globalData]
      split_ifs <;> rfl
    rw [he]
    exact Measurable.ite hgood
      (((S.driver.adapted c t).measurable).mono (S.filtration.le t) le_rfl) measurable_const
  let X := fun c ω ↦ BrownianTube.horizonPath
    (fun t ω ↦ (S.globalData ω).driver t c-∑ j, E.constant.matrix c j*control j t)
    (fun ω ↦ (((continuous_apply c).comp (S.globalData ω).driver.continuous).sub
      (continuous_finsetSum _ (fun j _ ↦ (hc j).const_mul _)))) H ω
  have hX (c) : Measurable (X c) :=
    BrownianTube.measurable_horizonPath
      (fun t ↦ (hm t c).sub measurable_const) _ _
  have hset (c) : MeasurableSet {ω | ‖X c ω‖ ≤ (∑ j, |E.constant.matrix c j|)*b} :=
    measurableSet_le (hX c).norm measurable_const
  have he : {ω | S.Good ω ∧ ∀ t ≤ H, ∀ c,
        |(S.globalData ω).driver t c - (∑ j, E.constant.matrix c j * control j t)| ≤
          (∑ j, |E.constant.matrix c j|) * b} =
      {ω | S.Good ω} ∩ ⋂ c, {ω | ‖X c ω‖ ≤ (∑ j, |E.constant.matrix c j|)*b} := by
    ext ω
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨hg,hw⟩
      refine ⟨hg,fun c ↦ (ContinuousMap.norm_le (X c ω) (by positivity)).mpr ?_⟩
      intro t
      exact hw t t.property.2 c
    · rintro ⟨hg,hw⟩
      refine ⟨hg,fun t ht c ↦ ?_⟩
      exact (ContinuousMap.norm_le (X c ω) (by positivity)).mp (hw c) ⟨t,bot_le,ht⟩
  rw [he]
  exact hgood.inter (MeasurableSet.iInter hset)

/-- Qualitative translated support on the actual constant-loading global run, with
both native clocks derived release by release. The reference's required
driver subtracts all writers; its primitive path and strict geometric
clearances must be constructed by a consumer. No actual outcome or
actual native record is a premise. -/
theorem admitted_controlled_path_positive (E : AdmittedExperiment Ω N n T Λ J)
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
    (j : Fin N) (mode : ∀ t ∈ Ico 0 (H : ℝ), R.mode t = heldMode (some j))
    (margins : ∀ t ∈ Icc 0 (H : ℝ), ∀ y : PhysicalState N n T Λ,
      ‖y.val - R.path.IccExtend H.coe_nonneg t‖ ≤ δ →
      ∀ c i, (0 ≤ E.mind.reads.guards c y i ↔ i = j)) :
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < E.ground.μ good ∧
      ∀ ω ∈ good,
        E.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc 0 (H : ℝ),
          ‖(E.data.toPhysicalNoiseData.globalData ω).state t -
            R.path.IccExtend H.coe_nonneg t‖ ≤ δ / 2 ∧
          (E.data.toPhysicalNoiseData.globalData ω).input t = R.input t ∧
          (E.data.toPhysicalNoiseData.globalData ω).pulse t = heldMode (some j)) ∧
        ∀ c m, (((E.data.toPhysicalNoiseData.globalData ω).native H c).search m).event =
          if (m : ℝ) * (E.data.toPhysicalNoiseData.globalData ω).pause c ≤ H then
            some ((m : ℝ) * (E.data.toPhysicalNoiseData.globalData ω).pause c,j) else none := by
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
      (hpulse : ∀ s ∈ Ico 0 (a : ℝ), G.pulse s = heldMode (some j)) :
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
  have hstate := controlled_held_focus G R (some j) hcorr (fun t ht y hc i ↦ by
    have hmi := margins t ht y (hc.trans (by linarith)) true i
    change (0 ≤ E.mind.reads.guards true y i ↔ some j = some i)
    rw [hmi]
    simp only [Option.some.injEq]
    exact eq_comm)
  refine ⟨hw,fun t ht ↦ ⟨(hstate t ht).1,hu t ht,(hstate t ht).2⟩,?_⟩
  intro c
  apply native_record_of_single_guard G c j
  intro t ht
  have hg := margins t ht (G.realPath t) ((hstate t ht).1.trans (by linarith)) c
  refine ⟨(hg j).mpr rfl,fun i hij ↦ lt_of_not_ge fun hi ↦ ?_⟩
  exact hij ((hg i).mp hi)

end
end MindFormal.A695LearningValue
