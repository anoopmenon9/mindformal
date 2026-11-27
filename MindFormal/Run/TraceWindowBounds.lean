import MindFormal.Run.ScoreCorridor
import MindFormal.Run.AssembledContinuation
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- D4 over an arbitrary later window of the original path. The lower
bound retains the entering trace and the upper bound charges the actual
activity ceiling. There is no reset at the left endpoint. -/
theorem physical_trace_window (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    {a t X : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hx : ∀ s ∈ Icc a t, mindActivity (G.state s) i ≤ X) :
    mindTrace (G.state a) i l*Real.exp (-G.data.rate l*(t-a)) ≤
      mindTrace (G.state t) i l ∧
    mindTrace (G.state t) i l ≤ mindTrace (G.state a) i l+G.data.rate l*X*(t-a) := by
  let r : ℝ → ℝ := fun s ↦ mindTrace (G.state s) i l
  let y : ℝ → ℝ := fun s ↦ Real.exp (G.data.rate l*s)*r s
  have hc : Continuous r := (continuous_apply _).comp G.state.continuous
  have hy : Continuous y := (by fun_prop : Continuous (fun s ↦ Real.exp (G.data.rate l*s))).mul hc
  have hdy (s : ℝ) (hs : s ∈ interior (Icc a t)) :
      HasDerivWithinAt y (Real.exp (G.data.rate l*s)*G.data.rate l*
        mindActivity (G.state s) i) (interior (Icc a t)) s := by
    rw [interior_Icc] at hs
    have hs0 : 0 < s := lt_of_le_of_lt ha hs.1
    have hd := (physicalGlobal_trace_derivative G s hs0.le i l).hasDerivAt (Ici_mem_nhds hs0)
    have he := (((hasDerivAt_id s).const_mul (G.data.rate l)).exp).mul hd
    simp only [id_eq,mul_one] at he
    change HasDerivWithinAt (fun s ↦ Real.exp (G.data.rate l*s)*mindTrace (G.state s) i l) _ _ _
    convert he.hasDerivWithinAt using 1
    all_goals first | rfl | ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) hy.continuousOn hdy
    (by
      intro s _
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (G.rate_nonneg l))
        ((G.realPath s).property.1 i))
  have hlow := mul_le_mul_of_nonneg_left (hm ⟨le_rfl,hat⟩ ⟨hat,le_rfl⟩ hat)
    (Real.exp_pos (-G.data.rate l*t)).le
  have hprod : Real.exp (-G.data.rate l*t)*Real.exp (G.data.rate l*t)=1 := by
    rw [← Real.exp_add]; simp
  have hleft : Real.exp (-G.data.rate l*t)*Real.exp (G.data.rate l*a)=
      Real.exp (-G.data.rate l*(t-a)) := by rw [← Real.exp_add]; congr 1; ring
  dsimp only [y,r] at hlow
  rw [← mul_assoc,← mul_assoc,hprod,hleft,one_mul] at hlow
  refine ⟨by nlinarith,?_⟩
  have hi := physicalGlobal_increment G (.inr (.inr (.inr (i,l)))) rfl ha hat
  have hd0 (s : ℝ) : G.driver s.toNNReal (.inr (.inr (.inr (i,l))))=0 :=
    G.driver_trace s.toNNReal i l
  rw [hd0,hd0] at hi
  simp only [assembledDrift,Sum.elim_inr,sub_zero,add_zero] at hi
  change mindTrace (G.state t) i l-mindTrace (G.state a) i l=_ at hi
  have hib := intervalIntegral.integral_mono_on hat
    (physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inr (i,l)))) ha hat)
    (intervalIntegrable_const (c := G.data.rate l*X)) (by
      intro s hs
      change G.data.rate l*(mindActivity (G.state s) i-mindTrace (G.state s) i l) ≤ _
      have hr0 := (G.realPath s).property.2 i l
      change 0 ≤ mindTrace (G.state s) i l at hr0
      exact mul_le_mul_of_nonneg_left (by linarith [hx s hs]) (G.rate_nonneg l))
  change (∫ s in a..t, G.data.rate l*(mindActivity (G.state s) i-mindTrace (G.state s) i l)) ≤ _ at hib
  rw [intervalIntegral.integral_const] at hib
  simp only [smul_eq_mul] at hib
  linarith

end
end MindFormal
