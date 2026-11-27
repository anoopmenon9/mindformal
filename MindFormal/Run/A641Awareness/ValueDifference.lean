import MindFormal.Run.PhysicalGlobalEquations
import MindFormal.Equations.AssembledRegularity
import MindFormal.Equations.PhysicalCoefficientRegularity

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

/-- Common original additive innovations cancel in the difference of two
signed value coordinates. Their individual paths need not be differentiable.
On a native returned-input prefix, the difference has the derivative of the
two complete III writers at the entering state. No III term is held. -/
theorem native_value_difference_derivative {N n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (R S : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin n) (a : T) (u : Fin N → ℝ) (hu : 0 ≤ u)
    {H : ℝ} (hH : 0<H)
    (inputR : ∀ t ∈ Ioo 0 H,R.input t=u)
    (inputS : ∀ t ∈ Ioo 0 H,S.input t=u)
    (entering : mindValue (R.state 0) i b a=mindValue (S.state 0) i b a)
    (driver : ∀ t,R.driver t (.inr (.inr (.inl (i,b,a))))=
      S.driver t (.inr (.inr (.inl (i,b,a))))) :
    HasDerivWithinAt
      (fun t ↦ mindValue (R.state t) i b a-mindValue (S.state t) i b a)
      (assembledDrift R.data u 0 (R.state 0) (.inr (.inr (.inl (i,b,a))))-
        assembledDrift S.data u 0 (S.state 0) (.inr (.inr (.inl (i,b,a)))))
      (Ici 0) 0 := by
  let c : CoordinateIndex (Fin N) n T Λ := .inr (.inr (.inl (i,b,a)))
  let f (D : PhysicalGlobalData N n T Λ) (t : ℝ) :=
    assembledDrift (extendMindData D.data) u 0 (D.state t) c
  have fc (D : PhysicalGlobalData N n T Λ) : Continuous (f D) := by
    have hc := (assembledDrift_localLipschitz (extendMindData D.data)
      (extendMindData_regular D.data D.regular)).continuous
    exact (continuous_apply c).comp
      (hc.comp (continuous_const.prodMk (continuous_const.prodMk D.state.continuous)))
  have f_original (D : PhysicalGlobalData N n T Λ) (t : ℝ) :
      f D t=assembledDrift D.data u 0 (D.state t) c := by
    exact congrFun (extendMindData_drift_eq D.data u 0 (D.state t) hu
      (by intro j;simp) (fun j ↦ (D.realPath t).property.2 j)) c
  have eqn (D : PhysicalGlobalData N n T Λ)
      (input : ∀ s ∈ Ioo 0 H,D.input s=u) (t : ℝ) (ht : t ∈ Ico 0 H) :
      D.state t c=D.state 0 c+(∫ s in (0:ℝ)..t,f D s)+D.driver t.toNNReal c := by
    have hd := physicalGlobal_coordinate_equation D t ht.1 c
    have hi : (∫ s in (0:ℝ)..t,
        assembledDrift D.data (D.input s) (D.pulse s) (D.state s) c)=
        ∫ s in (0:ℝ)..t,f D s := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht.1
      intro s hs
      change assembledDrift D.data (D.input s) (D.pulse s) (D.state s) c=f D s
      rw [f_original,input s ⟨hs.1,hs.2.trans ht.2⟩]
      rfl
    simpa only [hi,c,add_zero] using hd
  have feq : (fun t ↦ mindValue (R.state t) i b a-mindValue (S.state t) i b a)=ᶠ[𝓝[Ici 0] 0]
      (fun t ↦ ∫ s in (0:ℝ)..t,f R s-f S s) := by
    filter_upwards [Ico_mem_nhdsGE hH] with t ht
    rw [intervalIntegral.integral_sub ((fc R).intervalIntegrable _ _)
      ((fc S).intervalIntegrable _ _)]
    have hr := eqn R inputR t ht
    have hs := eqn S inputS t ht
    rw [driver] at hr
    change R.state 0 c=S.state 0 c at entering
    change R.state t c-S.state t c=_
    linarith only [hr,hs,entering]
  have hd : HasDerivAt (fun t ↦ ∫ s in (0:ℝ)..t,f R s-f S s) (f R 0-f S 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (((fc R).sub (fc S)).intervalIntegrable _ _)
      (((fc R).sub (fc S)).stronglyMeasurableAtFilter _ _) ((fc R).sub (fc S)).continuousAt
  rw [f_original,f_original] at hd
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem feq (by simp)

end
end MindFormal.A641Awareness
