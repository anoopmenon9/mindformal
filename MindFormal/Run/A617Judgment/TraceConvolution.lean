import MindFormal.Run.ScoreCorridor
set_option linter.style.header false

/-! D4 as its exact exponential convolution on the original global path. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem native_trace_convolution (R : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (R.state t) i l =
      expConv (R.data.rate l) (mindTrace (R.state 0) i l)
        (fun s ↦ mindActivity (R.state s) i) t := by
  let rate := R.data.rate l
  let x := fun s ↦ mindActivity (R.state s) i
  let r := fun s ↦ mindTrace (R.state s) i l
  have hc : Continuous (fun s ↦ Real.exp (rate*s)*r s) := by
    dsimp only [r,mindTrace]
    fun_prop
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun s ↦ Real.exp (rate*s)*r s) (Real.exp (rate*s)*rate*x s) s := by
    have hr := (physicalGlobal_trace_derivative R s hs.1.le i l).hasDerivAt
      (Ici_mem_nhds hs.1)
    convert (((hasDerivAt_id s).const_mul rate).exp).mul hr using 1
    · rfl
    · dsimp only [r,x,rate,id_eq]
      ring
  have hi : IntervalIntegrable (fun s ↦ Real.exp (rate*s)*rate*x s) volume 0 t :=
    (by dsimp only [x,mindActivity]; fun_prop :
      Continuous (fun s ↦ Real.exp (rate*s)*rate*x s)).intervalIntegrable 0 t
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc.continuousOn hd hi
  have he : (fun s ↦ Real.exp (rate*s)*rate*x s) =
      (fun s ↦ rate*(Real.exp (rate*s)*x s)) := by funext s; ring
  rw [he,intervalIntegral.integral_const_mul] at hf
  simp only [mul_zero,Real.exp_zero,one_mul] at hf
  have hee : Real.exp (-rate*t)*Real.exp (rate*t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  change r t = Real.exp (-rate*t)*(r 0+rate*∫ s in 0..t,Real.exp (rate*s)*x s)
  calc
    r t = (Real.exp (-rate*t)*Real.exp (rate*t))*r t := by rw [hee,one_mul]
    _ = Real.exp (-rate*t)*(r 0+rate*∫ s in 0..t,Real.exp (rate*s)*x s) := by
      rw [mul_assoc]
      congr 1
      linarith

end
end MindFormal.A617Judgment
