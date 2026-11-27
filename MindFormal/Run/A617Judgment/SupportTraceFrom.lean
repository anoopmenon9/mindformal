import MindFormal.Run.A617Judgment.TraceConvolution
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- D4 restarted at the actual entering trace, with no state reset. -/
theorem native_trace_convolution_from (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    mindTrace (G.state (a+t)) i l=
      expConv (G.data.rate l) (mindTrace (G.state a) i l)
        (fun s ↦ mindActivity (G.state (a+s)) i) t := by
  let rate := G.data.rate l
  let x := fun s ↦ mindActivity (G.state (a+s)) i
  let r := fun s ↦ mindTrace (G.state (a+s)) i l
  have hc : Continuous (fun s ↦ Real.exp (rate*s)*r s) := by
    dsimp only [r,mindTrace]
    fun_prop
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun u ↦ Real.exp (rate*u)*r u) (Real.exp (rate*s)*rate*x s) s := by
    have hpos : 0 < a+s := by linarith [hs.1]
    have hr := ((physicalGlobal_trace_derivative G (a+s) hpos.le i l).hasDerivAt
      (Ici_mem_nhds hpos)).comp s ((hasDerivAt_id s).const_add a)
    convert (((hasDerivAt_id s).const_mul rate).exp).mul hr using 1
    · funext u; simp only [r,Function.comp_apply,Pi.mul_apply,id_eq]
    · dsimp only [r,x,rate,id_eq,Function.comp_apply]
      ring
  have hi : IntervalIntegrable (fun s ↦ Real.exp (rate*s)*rate*x s) volume 0 t :=
    (by dsimp only [x,mindActivity]; fun_prop :
      Continuous (fun s ↦ Real.exp (rate*s)*rate*x s)).intervalIntegrable 0 t
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc.continuousOn hd hi
  have he : (fun s ↦ Real.exp (rate*s)*rate*x s)=
      (fun s ↦ rate*(Real.exp (rate*s)*x s)) := by funext s; ring
  rw [he,intervalIntegral.integral_const_mul] at hf
  simp only [mul_zero,Real.exp_zero,one_mul] at hf
  have hee : Real.exp (-rate*t)*Real.exp (rate*t)=1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hr0 : r 0=mindTrace (G.state a) i l := by simp only [r,add_zero]
  rw [← hr0]
  change r t=Real.exp (-rate*t)*(r 0+rate*∫ s in 0..t,Real.exp (rate*s)*x s)
  calc
    r t=(Real.exp (-rate*t)*Real.exp (rate*t))*r t := by rw [hee,one_mul]
    _=Real.exp (-rate*t)*(r 0+rate*∫ s in 0..t,Real.exp (rate*s)*x s) := by
      rw [mul_assoc]
      congr 1
      linarith

end
end MindFormal.A617Judgment
