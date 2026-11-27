import MindFormal.Example.PegAttempt.Instance
import MindFormal.Run.PegAttempt.Native
import MindFormal.Run.PegAttempt.Support
import MindFormal.Example.PageReductions.ActivityControl
import MindFormal.Run.SupportRecords

set_option linter.style.header false

/-! The actual native thought and attempted command on this peg world.
Acquisition and retention are established in Training and Retention.
This module's behavioral event is not a whole-clause 25.3.5 registration. -/
namespace MindFormal.PegAttempt
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def control (j : Fin 15) (t : ℝ≥0) : ℝ :=
  if j = 10 then (10000/epsilon) * max ((t : ℝ)-1/10) 0 else 0

theorem control_continuous (j : Fin 15) : Continuous (control j) := by
  unfold control
  split_ifs <;> fun_prop

theorem control_zero (j : Fin 15) : control j 0 = 0 := by
  simp [control]

theorem matrix_activity (i : Fin 3) (j : Fin 15) :
    constantNoise.matrix (.inr (.inl i)) j =
      if j = source (.inr (.inl i)) then epsilon else 0 := by
  change mind.amplitude (0,0,0) (.inr (.inl i)) j = _
  rw [loading]
  rfl

theorem activity_bill (i : Fin 3) :
    ∑ j, |constantNoise.matrix (.inr (.inl i)) j| = epsilon := by
  simp only [matrix_activity]
  rw [Finset.sum_eq_single (source (.inr (.inl i)))]
  · simp [abs_of_pos epsilon_pos]
  · intro j _ hj
    simp [hj]
  · simp

theorem activity_control (i : Fin 3) (t : ℝ≥0) :
    (∑ j, constantNoise.matrix (.inr (.inl i)) j * control j t) =
      if i = 1 then 10000 * max ((t : ℝ)-1/10) 0 else 0 := by
  simp only [matrix_activity,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  fin_cases i <;> norm_num [source,control,epsilon]; ring

variable {Ω : Type*} [MeasurableSpace Ω]

def controlEvent (G : EquationGround Ω (Fin 15)) (hG : CompletedEquationGround G) : Set Ω :=
  {ω | (experiment G hG).own.data.toPhysicalNoiseData.Good ω ∧
    ∀ t ≤ (experiment G hG).horizon, ∀ c,
      |((experiment G hG).supportHistory ω).driver t c -
        (∑ j, constantNoise.matrix c j * control j t)| ≤
          (∑ j, |constantNoise.matrix c j|) * (1/10000)}

theorem controlEvent_positive (G : EquationGround Ω (Fin 15)) (hG : CompletedEquationGround G) :
    0 < G.μ (controlEvent G hG) :=
  own_control_tube (experiment G hG) constantNoise control control_continuous control_zero
    (by norm_num)

theorem activity_driver (G : EquationGround Ω (Fin 15)) (hG : CompletedEquationGround G)
    {ω : Ω} (hω : ω ∈ controlEvent G hG) (i : Fin 3) (t : ℝ≥0) (ht : t ≤ 101 / 1000) :
    |((experiment G hG).supportHistory ω).driver t (.inr (.inl i)) -
      (if i = 1 then 10000 * max ((t : ℝ)-1/10) 0 else 0)| ≤ 1/1000000000000 := by
  have hh := hω.2 t (ht.trans (query_within_horizon G hG)) (.inr (.inl i))
  rw [activity_control,activity_bill] at hh
  norm_num [epsilon] at hh
  exact hh

theorem native_on_controlEvent (G : EquationGround Ω (Fin 15)) (hG : CompletedEquationGround G)
    {ω : Ω} (hω : ω ∈ controlEvent G hG) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 101/1000 ∧
      (experiment G hG).supportRecord (101/1000) true 0 ω = (s,Sum.inl 1) ∧
      (experiment G hG).supportRecord (101/1000) false 0 ω = (t,Sum.inl 1) ∧
      0 < mindActivity (((experiment G hG).supportHistory ω).state s) 1 := by
  let R := (experiment G hG).supportHistory ω
  have hν : R.data.activity.ν = 1 := by
    change (pegPreparationRational.ν : ℝ) = 1
    norm_num [pegPreparationRational]
  have hx0 (i : Fin 3) : mindActivity (R.state 0) i = 1/100 := by
    rw [physicalGlobal_state_zero]
    exact start_activity i
  have hrivals : ∀ t ∈ Icc (0 : ℝ) (101/1000), ∀ i : Fin 3, i ≠ 1 →
      mindActivity (R.state t) i < 2 := by
    intro t ht i hi
    have hh := quiet_activity R i (101/1000) (b := 1/1000000000000)
      (by norm_num) (by rw [hx0]; norm_num) (by
        intro a ha
        have hd := activity_driver G hG hω i a.toNNReal
          (Real.toNNReal_le_iff_le_coe.mpr ha.2)
        simpa only [hi,ite_false,sub_zero] using hd) t ht
    linarith
  have hrise : 4 ≤ mindActivity (R.state (101/1000)) 1 := by
    have hh := PageReductions.raise_global R 1 (101/1000)
      ⟨1/10,by norm_num,by norm_num⟩ (δ := 2/1000000000000) (A := 10000)
      (by norm_num) (by norm_num) (by
        intro t ht
        have ht' : (1 / 10 : ℝ) ≤ t ∧ t ≤ 101 / 1000 := by
          norm_num at ht
          exact ht
        have hd := activity_driver G hG hω 1 t.toNNReal
          (Real.toNNReal_le_iff_le_coe.mpr ht'.2)
        have hc := activity_driver G hG hω 1 (1/10)
          (show (1/10 : ℝ≥0) ≤ 101/1000 by
            exact_mod_cast (by norm_num : (1/10 : ℝ) ≤ 101/1000))
        simp only [ite_true, Real.coe_toNNReal t (by linarith [ht'.1]),
          max_eq_left (sub_nonneg.mpr ht'.1)] at hd
        norm_num at hc
        rw [hν]
        have hb := (abs_sub (R.driver t.toNNReal (.inr (.inl 1)) - 10000*(t-1/10))
          (R.driver (1/10) (.inr (.inl 1)))).trans (add_le_add hd hc)
        have hcut : (1/10 : ℝ).toNNReal = (1/10 : ℝ≥0) := by
          apply NNReal.coe_injective
          norm_num
        rw [hcut]
        convert hb using 1 <;> congr 1 <;> ring)
    rw [hν] at hh
    have he : Real.exp (-(1/1000:ℝ)) ≤ 1000/1001 := by
      rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
      nlinarith [Real.add_one_le_exp (1/1000:ℝ)]
    norm_num [referenceActivity] at hh
    nlinarith
  obtain ⟨s,t,hs,hst,ht,hf,ha,hx⟩ := thought_before_attempt R (101/1000) 1
    (p := 2) (q := 4) (by norm_num) (by norm_num) (by
      intro t i
      change min (mindActivity (R.state t) i-2)
        (mind.reads.attention (physicalReadState i (R.realPath t))-2) = _
      rw [attention_read]
      exact min_self _) (by
      intro t i
      change (if mind.reads.outputs i then
        mind.reads.output (physicalReadState i (R.realPath t))-4 else -1) = _
      rw [output_read]
      rfl) forbidden_is_output (by rw [hx0]; norm_num) hrivals hrise
  exact ⟨s,t,hs,hst,ht,
    ((experiment G hG).support_record_event_iff _ true 0 ω s 1).mpr hf,
    ((experiment G hG).support_record_event_iff _ false 0 ω t 1).mpr ha,hx⟩

end
end MindFormal.PegAttempt
