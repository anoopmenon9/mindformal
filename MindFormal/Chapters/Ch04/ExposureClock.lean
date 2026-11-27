import MindFormal.Chapters.Ch04.ActualEnvelopes
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
attribute [local instance] Classical.propDecidable
open Set MeasureTheory

/-- R6's closed exposure clock. -/
def exposureClock (lam p0 Q : ℝ) : ℝ := -Real.log (1-2*lam*Q/p0^2)/(2*lam)

/-- The exponential lower exposure reaches exactly Q at the printed clock. -/
theorem exposureClock_properties {lam p0 Q : ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p0) (hQ : 0 < Q) (hupper : Q < p0^2/(2*lam)) :
    0 ≤ exposureClock lam p0 Q ∧
      p0^2/(2*lam)*(1-Real.exp (-2*lam*exposureClock lam p0 Q))=Q := by
  have harg : 0 < 1-2*lam*Q/p0^2 := by
    have hu := (lt_div_iff₀ (by positivity : 0 < 2*lam)).mp hupper
    have hsq : 0 < p0^2 := sq_pos_of_pos hp0
    have hr : 2*lam*Q/p0^2 < 1 := (div_lt_one hsq).mpr (by linarith)
    linarith
  have hlog : Real.log (1-2*lam*Q/p0^2) ≤ 0 := Real.log_nonpos harg.le (by
    have : 0 ≤ 2*lam*Q/p0^2 := by positivity
    linarith)
  have hexp : Real.exp (-2*lam*exposureClock lam p0 Q)=1-2*lam*Q/p0^2 := by
    rw [exposureClock,show -2*lam*(-Real.log (1-2*lam*Q/p0^2)/(2*lam))=
      Real.log (1-2*lam*Q/p0^2) by field_simp,Real.exp_log harg]
  refine ⟨div_nonneg (neg_nonneg.mpr hlog) (by positivity),?_⟩
  rw [hexp]
  field_simp
  ; ring

theorem exposureClock_lower {lam p0 Q t : ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p0) (hQ : 0 < Q) (hupper : Q < p0^2/(2*lam))
    (ht : exposureClock lam p0 Q ≤ t) :
    Q ≤ p0^2/(2*lam)*(1-Real.exp (-2*lam*t)) := by
  have hp := exposureClock_properties hlam hp0 hQ hupper
  rw [← hp.2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht (by linarith : -2*lam ≤ 0))
  linarith

/-- R5 on the actual D4 path, with the actual entering trace. -/
theorem PhysicalGlobalData.trace_exposure_lower {N n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) (hlam : 0 < G.data.rate l) {p0 t : ℝ} (hp0 : 0 ≤ p0)
    (hstart : p0 ≤ mindTrace (G.state 0) i l) (ht : 0 ≤ t) :
    p0^2/(2*G.data.rate l)*(1-Real.exp (-2*G.data.rate l*t)) ≤
      ∫ s in (0 : ℝ)..t, mindTrace (G.state s) i l^2 := by
  have hlo (s : ℝ) (hs : s ∈ Icc 0 t) :
      p0^2*Real.exp (-2*G.data.rate l*s) ≤ mindTrace (G.state s) i l^2 := by
    have htr := (mul_le_mul_of_nonneg_right hstart (Real.exp_pos _).le).trans
      (actual_trace_lower G i l hs.1)
    have hp : 0 ≤ p0*Real.exp (-G.data.rate l*s) := mul_nonneg hp0 (Real.exp_pos _).le
    have he : (p0*Real.exp (-G.data.rate l*s))^2=p0^2*Real.exp (-2*G.data.rate l*s) := by
      rw [mul_pow,← Real.exp_nat_mul]
      congr 2 ; ring
    rw [← he]
    exact pow_le_pow_left₀ hp htr 2
  have hm := intervalIntegral.integral_mono_on (μ := volume) ht
    ((by fun_prop : Continuous (fun s : ℝ ↦ p0^2*Real.exp (-2*G.data.rate l*s))).intervalIntegrable _ _)
    ((by unfold mindTrace; fun_prop : Continuous (fun s : ℝ ↦ mindTrace (G.state s) i l^2)).intervalIntegrable _ _) hlo
  rw [exposure_integral hlam] at hm
  convert hm using 1 ; ring

/-- R4's displayed logarithm gives the exposure threshold exactly. -/
theorem discount_threshold_identity {η τ ζ A V D : ℝ}
    (hη : 0 < η) (hτ : 0 < τ) (hζ : 0 < |ζ|) (hA : 0 < A) (hV : 0 < V) (hD : 0 < D) :
    |ζ| *A*V*Real.exp (-(η/τ)*((τ/η)*Real.log (|ζ| *A*V/D)))=D := by
  have hnum : 0 < |ζ| *A*V := by positivity
  have hmul : -(η/τ)*((τ/η)*Real.log (|ζ| *A*V/D))= -Real.log (|ζ| *A*V/D) := by
    field_simp
    
  rw [hmul,Real.exp_neg,Real.exp_log (div_pos hnum hD)]
  field_simp

end
end MindFormal
