import MindFormal.Run.RestartedActivity
import MindFormal.Run.A595Carried.Trace

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The physical activity has only its original zero floor. The upper bound
is an event estimate from the complete normalized target and original driver. -/
theorem native_activity_box (G : PhysicalGlobalData N n T Λ) {H b : ℝ}
    (hb : 0≤b) (hb1 : b≤1/2)
    (hstart : ∀ i,mindActivity (G.state 0) i≤1)
    (hnoise : ∀ t∈Icc (0 : ℝ) H,∀ i,
      |G.driver t.toNNReal (.inr (.inl i))|≤b) :
    ∀ t∈Icc (0 : ℝ) H,∀ i,mindActivity (G.state t) i≤2 := by
  intro t ht i
  have h := (G.activity_from_bounds i le_rfl ht.1 (lo:=0) (hi:=1)
    le_rfl (by norm_num) (by norm_num) hb
    (fun s _ ↦ ⟨(G.target_bounds i s).1,by
      linarith [(G.target_bounds i s).2,G.data.activity.g_pos]⟩)
    (fun s hs ↦ by
      simpa only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] using
        hnoise s ⟨hs.1,hs.2.trans ht.2⟩ i)).2
  simp only [sub_zero,referenceActivity] at h
  nlinarith [mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hstart i)) (Real.exp_pos (-G.data.activity.ν*t)).le]

/-- Carried D4 traces remain in the same finite event box for any positive
trace rate. This is a consequence of their exact convolution, without a reset. -/
theorem native_trace_box (G : PhysicalGlobalData N n T Λ) {H : ℝ}
    (hrate : ∀ l,0<G.data.rate l)
    (hstart : ∀ i l,mindTrace (G.state 0) i l≤2)
    (hactivity : ∀ t∈Icc (0 : ℝ) H,∀ i,mindActivity (G.state t) i≤2) :
    ∀ t∈Icc (0 : ℝ) H,∀ i l,mindTrace (G.state t) i l≤2 := by
  intro t ht i l
  let a := G.data.rate l
  have ha : 0<a := hrate l
  have he : 0≤Real.exp (-a*t) := (Real.exp_pos _).le
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-a*(t-s))) := by fun_prop
  have hx : Continuous (fun s ↦ mindActivity (G.state s) i) := by
    unfold mindActivity
    fun_prop
  have hi : (∫ s in (0 : ℝ)..t,Real.exp (-a*(t-s))*mindActivity (G.state s) i)≤
      ∫ s in (0 : ℝ)..t,Real.exp (-a*(t-s))*2 :=
    intervalIntegral.integral_mono_on ht.1 ((hc.mul hx).intervalIntegrable _ _)
      ((hc.mul continuous_const).intervalIntegrable _ _)
      (fun s hs ↦ mul_le_mul_of_nonneg_left
        (hactivity s ⟨hs.1,hs.2.trans ht.2⟩ i) (Real.exp_pos _).le)
  have hb := mul_le_mul_of_nonneg_left hi ha.le
  rw [intervalIntegral.integral_mul_const] at hb
  have hprime (s : ℝ) : HasDerivAt (fun z ↦ Real.exp (-a*(t-z)))
      (a*Real.exp (-a*(t-s))) s := by
    convert (((hasDerivAt_id s).const_sub t).const_mul (-a)).exp using 1
    all_goals simp only [id_eq]
    all_goals ring
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s∈uIcc (0 : ℝ) t) ↦ hprime s)
    ((continuous_const.mul hc).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at hd
  simp only [sub_self,mul_zero,Real.exp_zero,sub_zero] at hd
  rw [A595Carried.actual_trace_convolution G i l ht.1]
  change Real.exp (-a*t)*mindTrace (G.state 0) i l+a*_≤2
  nlinarith [mul_le_mul_of_nonneg_left (hstart i l) he]

end
end MindFormal.A695LogicPaper.TC7
