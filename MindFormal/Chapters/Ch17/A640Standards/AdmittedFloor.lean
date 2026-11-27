import MindTag
import MindFormal.Run.A640Standards.ActivityFloor
import MindFormal.Example.A640Standards.AdditiveExperiment

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory ReflectedOU A617Market
open scoped NNReal ENNReal

attribute [local instance] Classical.decEq

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem admitted_floor (E : AdmittedExperiment Ω N n T Λ J) (i : Fin N) (j : J)
    {σ χ : ℝ} (hσ : 0 < σ) (hχ : 0 < χ) {H : ℝ≥0} (hH : 0 < H)
    (loading : ∀ k, E.constant.matrix (.inr (.inl i)) k = if k = j then σ else 0)
    (p ε : ℝ) :
    normalCDF (-(χ*(p+ε))/chi E.mind.activity.ν σ H) ≤
      E.ground.μ.real {ω | p+ε < (ReflectedLikelihoodPath.history E ω).x H i/χ} ∧
    0 < E.ground.μ.real {ω | p+ε < (ReflectedLikelihoodPath.history E ω).x H i/χ} ∧
    ¬ (∀ᵐ ω ∂E.ground.μ,(ReflectedLikelihoodPath.history E ω).x H i/χ = p) := by
  let := E.ground.probability
  let hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    ⟨E.ground.isBrownian,E.ground.adapted,E.ground.joint_independent,E.ground.future_independent⟩
  let W := (hB.brownian j).toIsPreBrownianReal.mk
  have hm := (hB.brownian j).toIsPreBrownianReal.measurable_mk
  have hb := BrownianAbsorption.scalarBrownianFiltration
    (hB.brownian j).toIsPreBrownianReal.isBrownianReal_mk hm
  let ν : ℝ≥0 := ⟨E.mind.activity.ν,E.mind.activity.ν_pos.le⟩
  have hl := endpoint_hasLaw hb (ν := ν)
    (by exact_mod_cast E.mind.activity.ν_pos) hσ
    (hB.brownian j).toIsPreBrownianReal.continuous_mk hm
    (Filter.Eventually.of_forall (fun _ _ ↦ rfl)) hH
  have hd : ∀ᵐ ω ∂E.ground.μ,endpoint ν σ
      (hB.brownian j).toIsPreBrownianReal.continuous_mk H ω ≤
        (ReflectedLikelihoodPath.history E ω).x H i := by
    filter_upwards [ReflectedLikelihoodPath.driver_original E,
      (hB.brownian j).mk_ae_forall_eq,(hB.brownian j).eval_zero_ae_eq_zero]
      with ω hw hv hz
    have he : NativeFloor.driverPath (ReflectedLikelihoodPath.history E ω) H i =
        loadedPath σ (hB.brownian j).toIsPreBrownianReal.continuous_mk H ω := by
      ext t
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      change (ReflectedLikelihoodPath.history E ω).driver t.val.toNNReal (.inr (.inl i)) = _
      rw [hw]
      simp only [loadedSum,loading,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      change σ*E.ground.brownian j t.val.toNNReal ω =
        σ*((hB.brownian j).toIsPreBrownianReal.mk (E.ground.brownian j) ⟨t,t.property.1⟩ ω-
          (hB.brownian j).toIsPreBrownianReal.mk (E.ground.brownian j) 0 ω)
      rw [hv ⟨(t : ℝ),ht0⟩,hv 0,hz,sub_zero,Real.toNNReal_of_nonneg ht0]
      rfl
    have hh := NativeFloor.lower_process (ReflectedLikelihoodPath.history E ω) H i
      ⟨H,H.coe_nonneg,le_rfl⟩
    rw [he] at hh
    exact hh
  exact dominated_halfNormal_read
    (chi_pos E.mind.activity.ν_pos hσ (show (0:ℝ) < H from hH)) hχ hl hd

/-- This is a constructed all-moving native counterexample family, so
the additive subclass used to refute a universal guarantee is nonempty. -/
@[clause "19.62" 1 2]
theorem result_admitted_counterexample_L641 (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) {χ : ℝ} (hχ : 0 < χ)
    {H : ℝ≥0} (hH : 0 < H) (i : Fin 4) (p ε : ℝ) :
    let E := AdditiveExample.experiment G hG
    0 < G.μ.real {ω | p+ε < (ReflectedLikelihoodPath.history E ω).x H i/χ} ∧
    ¬ (∀ᵐ ω ∂G.μ,(ReflectedLikelihoodPath.history E ω).x H i/χ = p) := by
  have h := admitted_floor (AdditiveExample.experiment G hG) i ()
    (by norm_num : (0:ℝ) < 1/1000000000000000) hχ hH
    (by intro k; cases k; simpa [AdditiveExample.experiment] using
      AdditiveExample.activity_loading i ()) p ε
  exact h.2

end
end MindFormal.A640Standards
