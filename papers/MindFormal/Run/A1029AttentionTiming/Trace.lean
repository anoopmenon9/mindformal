/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.PhysicalGlobalEquations
set_option linter.style.header false

/-! Paper 2, attention timing: D4 on a window of the run. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- D4 on a window: nonnegative activity gives `r_i(a + s) ≥ r_i(a) e^{−λs}`. -/
theorem trace_window_lower (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ) {a s : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) :
    mindTrace (G.state a) i l * Real.exp (-(G.data.rate l) * s) ≤
      mindTrace (G.state (a + s)) i l := by
  set lr := G.data.rate l with hlr
  have hl0 : 0 ≤ lr := G.rate_nonneg l
  let f : ℝ → ℝ := fun u ↦ Real.exp (lr * u) * mindTrace (G.state u) i l
  have hcont : Continuous (fun u ↦ mindTrace (G.state u) i l) :=
    (continuous_apply _).comp G.state.continuous
  have hfc : ContinuousOn f (Icc a (a + s)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont).continuousOn
  have hderiv (x : ℝ) (hx : x ∈ interior (Icc a (a + s))) :
      HasDerivWithinAt f (Real.exp (lr * x) * (lr * mindActivity (G.state x) i))
        (interior (Icc a (a + s))) x := by
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    have hr := (physicalGlobal_trace_derivative G x hx0.le i l).hasDerivAt (Ici_mem_nhds hx0)
    have he : HasDerivAt (fun u ↦ Real.exp (lr * u)) (Real.exp (lr * x) * lr) x := by
      simpa using ((hasDerivAt_id x).const_mul lr).exp
    apply HasDerivAt.hasDerivWithinAt
    convert he.mul hr using 1
    ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a (a + s)) hfc hderiv (by
    intro x hx
    rw [interior_Icc] at hx
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hl0 ((G.realPath x).property.1 i)))
  have h := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  simp only [f] at h
  have hinv : Real.exp (-lr * s) * Real.exp (lr * (a + s)) = Real.exp (lr * a) := by
    rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos (-lr * s)
  have h2 := mul_le_mul_of_nonneg_left h hpos.le
  rw [← mul_assoc, ← mul_assoc, mul_comm (Real.exp (-lr * s)) (Real.exp (lr * a)),
    mul_assoc, hinv] at h2
  have hea := Real.exp_pos (lr * a)
  have : Real.exp (-lr * s) * mindTrace (G.state a) i l ≤ mindTrace (G.state (a + s)) i l := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_left hc hea
    nlinarith [mul_comm (Real.exp (lr * a)) (Real.exp (-lr * s) * mindTrace (G.state a) i l)]
  linarith [mul_comm (mindTrace (G.state a) i l) (Real.exp (-lr * s))]

end
end MindFormal.A1029AttentionTiming
