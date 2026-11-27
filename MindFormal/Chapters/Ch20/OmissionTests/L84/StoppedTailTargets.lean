import MindFormal.Chapters.Ch20.OmissionTests.L84.StoppingBounds

set_option linter.style.header false

/-! Improved target and activity bounds inside a proposed stopped-tail
enclosure. These implications are the estimates used to exclude its first
exit; the enclosure is not offered as a full omission theorem. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem stopped_tail_quiet (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) {t : ℝ} (hTt : instructionWindow ≤ t)
    (hlamCap : (lam : ℝ) ≤ 10 ^ 15)
    (hinput : ∀ u ∈ Icc 0 t, G.input u = instructionOnly u)
    (hnoise : ∀ u ∈ Icc 0 t, ∀ j, |G.driver u.toNNReal j| ≤ 1 / 1000000)
    (hW : ∀ u ∈ Icc instructionWindow t, ∀ i j,
      |mindRelation (G.state u) i j - mindRelation omissionStart i j| ≤ 1)
    (hsmall : ∀ u ∈ Icc instructionWindow t, ∀ i : Fin 6,
      i ≠ 4 → G.x u i ≤ 1/100000) :
    (∀ u ∈ Icc 0 t, ∀ i : Fin 6, i ≠ 4 → G.target i u = 0) ∧
    (∀ u ∈ Icc instructionTail t, G.target 4 u = 0) := by
  have hphys := omission_activity_trace_box hν hlam noise G hdata hstart
    (fun u hu i ↦ hnoise u hu _)
  have hinitial := native_instruction_quench hν hlam noise G hdata hstart hlamCap
    (fun u hu ↦ hinput u ⟨hu.1,hu.2.trans hTt⟩)
    (fun u hu j ↦ hnoise u ⟨hu.1,hu.2.trans hTt⟩ j)
  constructor
  · intro u hu i hi
    by_cases hpre : u ≤ instructionWindow
    · exact hinitial u ⟨hu.1,hpre⟩ i hi
    · have hpost : u ∈ Icc instructionWindow t := ⟨(le_of_not_ge hpre),hu.2⟩
      unfold PhysicalGlobalData.target
      rw [hdata,hinput u hu]
      apply rest_target_zero hν hlam noise _ (hW u hpost) (hphys u hu).1
        (hphys u hu).2 (hsmall u hpost) _ _ (G.pulse_mem u) i
      simp [instructionOnly,hi]
  · intro u hu
    have hu0 : u ∈ Icc 0 t := ⟨instruction_tail_order.1.le.trans
      (instruction_tail_order.2.1.le.trans hu.1),hu.2⟩
    have hup : u ∈ Icc instructionWindow t :=
      ⟨instruction_tail_order.2.1.le.trans hu.1,hu.2⟩
    unfold PhysicalGlobalData.target
    rw [hdata,hinput u hu0]
    apply rest_target_zero hν hlam noise _ (hW u hup) (hphys u hu0).1
      (hphys u hu0).2 (hsmall u hup) _ _ (G.pulse_mem u) 4
    simpa only [instructionOnly,ite_true] using instruction_tail_load hu.1

/-- The whole instruction activity integral is small: pay its possible
peak only until the finite decay time, and its quiet tail by inverse rate. -/
theorem stopped_instruction_integral (G : PhysicalGlobalData 6 1 Unit Unit)
    {t b : ℝ} (ht : 0 ≤ t) (ht3 : t ≤ 3) (hb : 0 ≤ b)
    (hx : ∀ u ∈ Icc 0 t, G.x u 4 ≤ 2)
    (hnoise : ∀ u ∈ Icc 0 t, |G.driver u.toNNReal (.inr (.inl 4))| ≤ b)
    (hquiet : ∀ u ∈ Icc instructionTail t, G.target 4 u = 0) :
    (∫ u in (0:ℝ)..t, G.x u 4) ≤
      2*instructionTail + 2/G.data.activity.ν + 12*b := by
  have hS : 0 ≤ instructionTail := by norm_num [instructionTail]
  have hν : 0 ≤ 2/G.data.activity.ν := div_nonneg (by norm_num) G.data.activity.ν_pos.le
  by_cases htS : t ≤ instructionTail
  · have hI : (∫ u in (0:ℝ)..t, G.x u 4) ≤ 2*t := by
      calc
        _ ≤ ∫ _u in (0:ℝ)..t, (2:ℝ) := intervalIntegral.integral_mono_on ht
          (activity_interval_integrable G 4 0 t) intervalIntegrable_const hx
        _ = _ := by simp [mul_comm]
    nlinarith
  · have hSt : instructionTail ≤ t := le_of_not_ge htS
    have hI : (∫ u in (0:ℝ)..instructionTail, G.x u 4) ≤ 2*instructionTail := by
      calc
        _ ≤ ∫ _u in (0:ℝ)..instructionTail, (2:ℝ) :=
          intervalIntegral.integral_mono_on hS
            (activity_interval_integrable G 4 0 instructionTail) intervalIntegrable_const
            (fun u hu ↦ hx u ⟨hu.1,hu.2.trans hSt⟩)
        _ = _ := by simp [mul_comm]
    have htail := quiet_activity_integral_coarse G 4 hS hSt (by norm_num)
      (hx instructionTail ⟨hS,hSt⟩) hnoise hquiet
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (activity_interval_integrable G 4 0 instructionTail)
      (activity_interval_integrable G 4 instructionTail t)
    have hdur : t-instructionTail ≤ 3 := by linarith
    have hbn := mul_le_mul_of_nonneg_left hdur (by positivity : 0 ≤ 4*b)
    linarith

/-- All six activity integrals admit one strict finite bill. Only the
instruction pays the short possible peak; the others are quiet from zero. -/
theorem stopped_activity_integrals (G : PhysicalGlobalData 6 1 Unit Unit)
    {t b : ℝ} (ht : 0 ≤ t) (ht3 : t ≤ 3) (hb : 0 ≤ b)
    (hx : ∀ u ∈ Icc 0 t, ∀ i, G.x u i ≤ 2)
    (hstart : ∀ i, G.x 0 i ≤ 1)
    (hnoise : ∀ u ∈ Icc 0 t, ∀ i, |G.driver u.toNNReal (.inr (.inl i))| ≤ b)
    (hquiet : ∀ u ∈ Icc 0 t, ∀ i : Fin 6, i ≠ 4 → G.target i u = 0)
    (hq4 : ∀ u ∈ Icc instructionTail t, G.target 4 u = 0) :
    ∀ i, (∫ u in (0:ℝ)..t, G.x u i) ≤
      2*instructionTail + 2/G.data.activity.ν + 12*b := by
  intro i
  by_cases hi : i = 4
  · subst i
    exact stopped_instruction_integral G ht ht3 hb (fun u hu ↦ hx u hu 4)
      (fun u hu ↦ hnoise u hu 4) hq4
  · have hI := quiet_activity_integral_coarse G i le_rfl ht (by norm_num)
      (hstart i) (fun u hu ↦ hnoise u hu i) (fun u hu ↦ hquiet u hu i hi)
    have hdur := mul_le_mul_of_nonneg_left ht3 (by positivity : 0 ≤ 4*b)
    have hS : 0 ≤ instructionTail := by norm_num [instructionTail]
    have hν := G.data.activity.ν_pos
    simp only [sub_zero] at hI
    have hdiv : 1/G.data.activity.ν ≤ 2/G.data.activity.ν :=
      div_le_div_of_nonneg_right (by norm_num) hν.le
    linarith

end
end MindFormal.OmissionTests.L84
