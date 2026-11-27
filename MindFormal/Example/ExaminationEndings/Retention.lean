import MindFormal.Example.ExaminationEndings.OwnEvent
set_option linter.style.header false
set_option linter.style.whitespace false

/-! The small positive activity and trace clocks are retained. Their
finite motion is derived on the coefficient-box event, not held away. -/
namespace MindFormal.ExaminationEndings.EndingCandidate
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (P : EquationGround Ω Unit) (hP : CompletedEquationGround P)
  (early : Bool) (ω : Ω)

theorem activity_near_one
    (hb : ∀ t ∈ Icc (0:ℝ) 3,
      InCorridorBox endingStart.val (10001/10000) (10001/10000) 1 20
        (((experiment P hP early).supportHistory ω).state t) ∧
      ∀ c, |((experiment P hP early).supportHistory ω).driver t.toNNReal c| < small)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 3) :
    |mindActivity (((experiment P hP early).supportHistory ω).state t) 0-1| ≤ 1/1000000 := by
  let G := (experiment P hP early).supportHistory ω
  have hν : G.data.activity.ν = small := by
    change ((rate:ℚ):ℝ) = small
    norm_num [rate, small]
  have h0 : mindActivity (G.state 0) 0 = 1 := by
    rw [physicalGlobal_state_zero]
    rfl
  have hc := G.activity_near_targetConv 0
    (fun s hs ↦ (hb s hs).2 (.inr (.inl 0)) |>.le) t ht
  have hl : 1-small*t ≤ G.targetConv 0 t := by
    rw [PhysicalGlobalData.targetConv, h0, hν, expConv_eq]
    have hi : 0 ≤ ∫ s in (0:ℝ)..t, Real.exp (-small*(t-s))*G.target 0 s :=
      intervalIntegral.integral_nonneg ht.1 (fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (G.target_bounds 0 s).1)
    nlinarith [Real.add_one_le_exp (-small*t), small_pos.le]
  have hu : G.targetConv 0 t ≤ 1 := by
    have he := G.targetConv_le 0 ht.1
    rw [h0] at he
    have hg := G.data.activity.g_pos
    rw [max_eq_left (by linarith)] at he
    exact he
  have hx := abs_le.mp hc
  apply abs_le.mpr
  norm_num [small] at *
  constructor <;> nlinarith [ht.2]

theorem trace_near_one
    (hb : ∀ t ∈ Icc (0:ℝ) 3,
      InCorridorBox endingStart.val (10001/10000) (10001/10000) 1 20
        (((experiment P hP early).supportHistory ω).state t) ∧
      ∀ c, |((experiment P hP early).supportHistory ω).driver t.toNNReal c| < small)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 3) :
    |mindTrace (((experiment P hP early).supportHistory ω).state t) 0 ()-1| ≤ 1/1000000 := by
  let G := (experiment P hP early).supportHistory ω
  have h0 : mindTrace (G.state 0) 0 () = 1 := by
    rw [physicalGlobal_state_zero]
    rfl
  have he := physicalGlobal_increment G (.inr (.inr (.inr (0,())))) rfl le_rfl ht.1
  change mindTrace (G.state t) 0 ()-mindTrace (G.state 0) 0 () = _ at he
  have hr (s : ℝ) :
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
        (.inr (.inr (.inr (0,())))) =
      small*(mindActivity (G.state s) 0-mindTrace (G.state s) 0 ()) := by
    change ((rate:ℚ):ℝ)*_ = _
    norm_num [rate, small]
  have hz (r : ℝ≥0) : G.driver r (.inr (.inr (.inr (0,())))) = 0 :=
    G.driver_trace r 0 ()
  simp only [hr, hz, sub_self, add_zero, h0] at he
  rw [he]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := t) (C := (1/10000000:ℝ)) (fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      have hbox := (hb s ⟨hs.1.le, hs.2.trans ht.2⟩).1
      have hx := hbox.1 0
      have hp := hbox.2.1 0 ()
      change ‖small*(mindActivity (G.state s) 0-mindTrace (G.state s) 0 ())‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos small_pos]
      have hd : |mindActivity (G.state s) 0-mindTrace (G.state s) 0 ()| ≤
          10001/10000 := abs_le.mpr ⟨by linarith, by linarith⟩
      norm_num [small]
      nlinarith)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hi
  nlinarith [ht.2]

end
end MindFormal.ExaminationEndings.EndingCandidate
