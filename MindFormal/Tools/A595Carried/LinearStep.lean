import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

/-- An anchored scalar phase follows from its integral equation on the open
phase interval. Values of the field at the two event times do not matter. -/
theorem linear_step {a b c target : ℝ} (hab : a≤ b) (hc : 0≤ c)
    (w D : ℝ → ℝ) (hw : Continuous w)
    (inc : ∀ z∈Icc a b,w b-w z=∫ s in z..b,D s)
    (field : ∀ s∈Ioo a b,D s=c*(target-w s)) :
    w b=target+(w a-target)*Real.exp (-c*(b-a)) := by
  let e := fun s : ℝ ↦ target+(w a-target)*Real.exp (-c*(s-a))
  have ed (s : ℝ) : HasDerivAt e (c*(target-e s)) s := by
    convert ((((hasDerivAt_id s).sub_const a).const_mul (-c)).exp.const_mul
      (w a-target)).const_add target using 1
    · rfl
    · dsimp only [e,id_eq]
      ring
  have ec : Continuous e := continuous_const.add
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))))
  have hinc (z : ℝ) (hz : z∈Icc a b) :
      (w b-e b)-(w z-e z)=∫ s in z..b,-c*(w s-e s) := by
    have hwi : IntervalIntegrable (fun s ↦ c*(target-w s)) volume z b :=
      (continuous_const.mul (continuous_const.sub hw)).intervalIntegrable z b
    have hei : IntervalIntegrable (fun s ↦ c*(target-e s)) volume z b :=
      (continuous_const.mul (continuous_const.sub ec)).intervalIntegrable z b
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ed s) hei
    have hf : (∫ s in z..b,D s)=∫ s in z..b,c*(target-w s) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hz.2
      intro s hs
      exact field s ⟨hz.1.trans_lt hs.1,hs.2⟩
    rw [show (w b-e b)-(w z-e z)=(w b-w z)-(e b-e z) by ring,
      inc z hz,hf,← he]
    rw [← intervalIntegral.integral_sub hwi hei]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have hs : w a-e a=0 := by simp [e]
  have upper : w b-e b≤ 0 := by
    have h := barrier_upper_le (b := 0) hab (fun s ↦ w s-e s)
      (fun s ↦ -c*(w s-e s)) (fun _ ↦ 0) (fun _ ↦ 0)
      (hw.sub ec).continuousOn
      ((continuous_const.mul (hw.sub ec)).intervalIntegrable a b) intervalIntegrable_const
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
      (fun z hz _ ↦ by simpa using (hinc z hz).le)
      (fun s _ hp ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hp.le)
      hs.le
    simpa using h
  have lower : 0≤ w b-e b := by
    have h := barrier_upper_le (b := 0) hab (fun s ↦ -(w s-e s))
      (fun s ↦ c*(w s-e s)) (fun _ ↦ 0) (fun _ ↦ 0)
      (hw.sub ec).neg.continuousOn
      ((continuous_const.mul (hw.sub ec)).intervalIntegrable a b) intervalIntegrable_const
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
      (fun z hz _ ↦ by
        rw [show (fun s ↦ c*(w s-e s))=(fun s ↦ -(-c*(w s-e s))) by funext s; ring,
          intervalIntegral.integral_neg]
        linarith [hinc z hz])
      (fun s _ hp ↦ mul_nonpos_of_nonneg_of_nonpos hc (by linarith))
      (by rw [hs]; simp)
    simpa using h
  change w b=e b
  linarith

end
end MindFormal.A595Carried
