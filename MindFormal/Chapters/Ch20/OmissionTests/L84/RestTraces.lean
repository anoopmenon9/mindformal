import MindFormal.Chapters.Ch20.OmissionTests.L84.CommonRest

set_option linter.style.header false

/-! The common rest removes the immediate D4 difference as well as
activity. The entering traces are carried from the actual examination;
they are neither reset nor frozen. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- The usual integrating-factor bound, applied to the existing actual
D4 derivative on the particular six-content run. -/
theorem rest_trace_decay (G : PhysicalGlobalData 6 1 Unit Unit) (i : Fin 6)
    {a t X R : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hX : 0 ≤ X)
    (hr0 : mindTrace (G.state a) i () ≤ R)
    (hx : ∀ u ∈ Icc a t, G.x u i ≤ X) :
    mindTrace (G.state t) i () ≤ X+R*Real.exp (-G.data.rate ()*(t-a)) := by
  let lr := G.data.rate ()
  have hl0 : 0 ≤ lr := G.rate_nonneg ()
  let f : ℝ → ℝ := fun u ↦ Real.exp (lr*(u-a))*(mindTrace (G.state u) i ()-X)
  have hc : Continuous (fun u ↦ mindTrace (G.state u) i ()) :=
    (continuous_apply _).comp G.state.continuous
  have hfc : ContinuousOn f (Icc a t) := by dsimp [f]; fun_prop
  have hd (u : ℝ) (hu : u ∈ interior (Icc a t)) :
      HasDerivWithinAt f (Real.exp (lr*(u-a))*(lr*(G.x u i-X)))
        (interior (Icc a t)) u := by
    rw [interior_Icc] at hu
    have hu0 : 0 < u := lt_of_le_of_lt ha hu.1
    have hr := (physicalGlobal_trace_derivative G u hu0.le i ()).hasDerivAt (Ici_mem_nhds hu0)
    have he : HasDerivAt (fun v ↦ Real.exp (lr*(v-a)))
        (Real.exp (lr*(u-a))*lr) u := by
      simpa using (((hasDerivAt_id u).sub_const a).const_mul lr).exp
    have hp := he.mul (hr.sub_const X)
    apply HasDerivAt.hasDerivWithinAt
    convert hp using 1
    dsimp only [lr,PhysicalGlobalData.x]
    ring
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a t) hfc hd (by
    intro u hu
    rw [interior_Icc] at hu
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos hl0 (sub_nonpos.mpr (hx u ⟨hu.1.le,hu.2.le⟩))))
  have hft := hanti ⟨le_rfl,hat⟩ ⟨hat,le_rfl⟩ hat
  simp only [f,sub_self,mul_zero,Real.exp_zero,one_mul] at hft
  have hinv : Real.exp (-lr*(t-a))*Real.exp (lr*(t-a)) = 1 := by
    rw [←Real.exp_add]
    ring_nf
    simp
  have hp := Real.exp_pos (-lr*(t-a))
  have hm := mul_le_mul_of_nonneg_left hft hp.le
  rw [←mul_assoc,hinv,one_mul] at hm
  have hR := mul_le_mul_of_nonneg_left
    (show mindTrace (G.state a) i ()-X ≤ R by linarith) hp.le
  dsimp only [lr] at hm hR
  nlinarith

theorem common_rest_trace_small (G : PhysicalGlobalData 6 1 Unit Unit)
    (hrate : G.data.rate () = (10 ^ 15 : ℝ))
    (hstart : ∀ i, mindTrace (G.state (7 / 2)) i () ≤ 2)
    (hx : ∀ u ∈ Icc (7 / 2 : ℝ) 4, ∀ i, G.x u i ≤ 1 / 10 ^ 10) :
    ∀ i, mindTrace (G.state 4) i () ≤ 1/100000 := by
  have hd : (10^10 : ℝ) ≤ Real.exp ((10 ^ 15 : ℝ)/2) := by
    linarith [Real.add_one_le_exp ((10 ^ 15 : ℝ)/2)]
  have hi : Real.exp (-((10 ^ 15 : ℝ)/2)) ≤ 1 / 10 ^ 10 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) hd
  intro i
  have hr := rest_trace_decay G i (by norm_num : (0 : ℝ) ≤ 7 / 2)
    (by norm_num : (7 / 2 : ℝ) ≤ 4) (by norm_num) (hstart i) (fun u hu ↦ hx u hu i)
  rw [hrate] at hr
  norm_num at hr hi ⊢
  linarith

end
end MindFormal.OmissionTests.L84
