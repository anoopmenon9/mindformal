import MindFormal.Run.A617Settling.Evolution
import MindFormal.Run.A617Settling.Trace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Estimates of the installed physical equations, including residual starts. -/
namespace MindFormal.A617Settling.Evolution
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- D4 restarted at the actual entering trace, with no state reset. -/
theorem native_trace_convolution_from (G : Evolution N n T Λ)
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
    have hr := ((G.trace_derivative (a+s) hpos.le i l).hasDerivAt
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

theorem unit_convolution_const (t : ℝ) :
    expConv 1 0 (fun _ ↦ (1 : ℝ)) t = 1 - Real.exp (-t) := by
  rw [expConv_eq]
  simpa only [mul_zero, zero_add, one_mul, mul_one, neg_one_mul] using
    expKernel_integral (by norm_num : (0 : ℝ) < 1) t

/-- A block with activity at least one gives the exact D4 lower bound
from its actual nonnegative entering trace. No trace reset is performed. -/
theorem trace_block_lower (G : Evolution N n T Λ) (i : Fin N) (l : Λ)
    (hrate : G.data.rate l = 1) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hx : ∀ u ∈ Icc a (a + t), 1 ≤ mindActivity (G.state u) i) :
    1 - Real.exp (-t) ≤ mindTrace (G.state (a + t)) i l := by
  rw [native_trace_convolution_from G i l ha ht, hrate]
  rw [← unit_convolution_const t]
  have hi : IntervalIntegrable (fun s : ℝ ↦ mindActivity (G.state (a + s)) i)
      volume 0 t := (by unfold mindActivity; fun_prop : Continuous
        (fun s : ℝ ↦ mindActivity (G.state (a + s)) i)).intervalIntegrable _ _
  apply expConv_mono (by norm_num : (0 : ℝ) < 1) ht
    ((G.realPath a).property.2 i l) intervalIntegrable_const hi
  intro u hu
  exact hx (a + u) ⟨by linarith only [hu.1], by linarith only [hu.2]⟩

/-- Once the original activity stays above one from block time one to
four, every time in [2,4] has trace at least 1-exp(-1). -/
theorem trace_excitation (G : Evolution N n T Λ) (i : Fin N) (l : Λ)
    (hrate : G.data.rate l = 1) {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ u ∈ Icc (a + 1) (a + 4), 1 ≤ mindActivity (G.state u) i)
    {t : ℝ} (ht : t ∈ Icc 2 4) :
    1 - Real.exp (-1) ≤ mindTrace (G.state (a + t)) i l := by
  have h := trace_block_lower G i l hrate (a := a + 1) (t := t - 1)
    (by linarith) (by linarith only [ht.1]) (by
      intro u hu
      apply hx u
      constructor
      · exact hu.1
      · linarith only [hu.2, ht.2])
  have he : Real.exp (-(t - 1)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by linarith only [ht.1])
  have heq : a + 1 + (t - 1) = a + t := by ring
  rw [heq] at h
  linarith

theorem trace_block_upper (G : Evolution N n T Λ) (i : Fin N) (l : Λ)
    (hrate : G.data.rate l = 1) {a t B : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hx : ∀ u ∈ Icc (0 : ℝ) t, mindActivity (G.state (a + u)) i ≤ B) :
    mindTrace (G.state (a + t)) i l ≤
      Real.exp (-t) * mindTrace (G.state a) i l + (1 - Real.exp (-t)) * B := by
  rw [native_trace_convolution_from G i l ha ht, hrate]
  have hi : IntervalIntegrable (fun s : ℝ ↦ mindActivity (G.state (a + s)) i)
      volume 0 t := (by unfold mindActivity; fun_prop : Continuous
        (fun s : ℝ ↦ mindActivity (G.state (a + s)) i)).intervalIntegrable _ _
  have hm := expConv_mono (x₀ := mindTrace (G.state a) i l)
    (by norm_num : (0 : ℝ) < 1) ht le_rfl hi
    (intervalIntegrable_const (c := B)) hx
  apply hm.trans_eq
  rw [expConv_eq, intervalIntegral.integral_mul_const]
  have hh := expKernel_integral (by norm_num : (0 : ℝ) < 1) t
  simp only [one_mul, neg_one_mul] at hh ⊢
  rw [hh]

end
end MindFormal.A617Settling.Evolution
