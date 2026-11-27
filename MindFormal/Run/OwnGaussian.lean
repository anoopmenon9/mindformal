import MindFormal.Run.OwnIntegralParts
import MindFormal.Tools.JointDeterministicGaussian
set_option linter.style.header false

/-! Gaussian distribution and entering independence of a deterministic native loading.
Determinism is an explicit held-loading subclass, not asserted for an adapted loading. -/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open ItoFiltration

namespace StateExperiment
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- The native limiting row equals the deterministic lift when the actual own loading
equals the indicated time-L² function on almost every path and horizon time. -/
theorem ownRow_eq_deterministic (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (E.horizon : ℝ))))
    (hdet : ∀ j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.ownLoading ω s c j = f j (s : ℝ)) (j : J) :
    haveI := E.ground.probability
    E.ownRow c hrow j = deterministicLp E.horizon (f j) := by
  have := E.ground.probability
  let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
  have hf : StronglyMeasurable[E.ground.filtration.predictable]
      (fun z : ℝ≥0 × Ω ↦ f j (z.1 : ℝ)) :=
    (Lp.stronglyMeasurable (f j)).comp_measurable
      (NNReal.continuous_coe.measurable.comp predictable_fst)
  have he := ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration) (μ := E.ground.μ)
    ((Lp.stronglyMeasurable (deterministicLp (μ := E.ground.μ)
      (ℱ := E.ground.filtration) E.horizon (f j))).measurableSet_eq_fun hf)
    (coeFn_deterministicLp E.horizon (f j))
  apply Lp.ext
  apply ae_predMeasure_of_ae_horizon E.horizon
    ((Lp.stronglyMeasurable (E.ownRow c hrow j)).measurableSet_eq_fun
      (Lp.stronglyMeasurable (deterministicLp E.horizon (f j))))
  filter_upwards [E.ownRow_native c hrow j, he, hdet j] with ω h1 h2 h3
  filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
  exact hs1.trans (hs3.trans hs2.symm)

/-- The actual own driver with deterministic loading is centered Gaussian with the exact
sum of the sources' loading energies. Zero rows and correlated rows use the same formula. -/
theorem ownPath_hasLaw_gaussian (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (E.horizon : ℝ))))
    (hdet : ∀ j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.ownLoading ω s c j = f j (s : ℝ)) :
    HasLaw (fun ω ↦ E.ownPath E.horizon ω c)
      (gaussianReal 0 (∑ j, ‖f j‖ ^ 2).toNNReal) E.ground.μ := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hroweq : E.ownRow c hrow = fun j ↦ deterministicLp E.horizon (f j) :=
    funext (E.ownRow_eq_deterministic c hrow f hdet)
  have he := (E.ownPath_eq_integral c hrow).mono fun _ h ↦ h E.horizon
  rw [hroweq] at he
  exact (itoVec_deterministic_hasLaw hB E.horizon f).congr
    (EventuallyEq.trans he (itoVecCont_terminal hB E.horizon _))

/-- The native deterministic-loading innovation is independent of all entering information
known at time zero, including a random entering state on an enlarged ground filtration. -/
theorem ownPath_indep_start (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (E.horizon : ℝ))))
    (hdet : ∀ j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.ownLoading ω s c j = f j (s : ℝ))
    {S : Type*} [MeasurableSpace S] {X : Ω → S} (hX : Measurable[E.ground.filtration 0] X) :
    IndepFun X (fun ω ↦ E.ownPath E.horizon ω c) E.ground.μ := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hroweq : E.ownRow c hrow = fun j ↦ deterministicLp E.horizon (f j) :=
    funext (E.ownRow_eq_deterministic c hrow f hdet)
  have he := (E.ownPath_eq_integral c hrow).mono fun _ h ↦ h E.horizon
  rw [hroweq] at he
  exact (itoVec_deterministic_indep_start hB E.horizon hX f).congr (ae_eq_refl X)
    (EventuallyEq.trans he (itoVecCont_terminal hB E.horizon _)).symm

/-- 23.10, PV20.1.7: deterministic matching on the own loading identifies
the own driver with the deterministic integral. Only the deterministic L²
loading and its almost-everywhere equality on the actual run are held;
amplitudes away from that run need not satisfy a global row bound. -/
theorem ownPath_eq_deterministic (c : CoordinateIndex (Fin N) n T Λ)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (E.horizon : ℝ))))
    (hdet : ∀ j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.ownLoading ω s c j = f j (s : ℝ)) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t, E.ownPath t ω c =
      itoVecCont E.ground.brownian E.horizon
        (fun j ↦ deterministicLp (μ := E.ground.μ) (ℱ := E.ground.filtration)
          E.horizon (f j)) t ω := by
  have := E.ground.probability
  apply E.ownPath_eq_integral_of_loading
  intro j
  let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
  have hf : StronglyMeasurable[E.ground.filtration.predictable]
      (fun z : ℝ≥0 × Ω ↦ f j (z.1 : ℝ)) :=
    (Lp.stronglyMeasurable (f j)).comp_measurable
      (NNReal.continuous_coe.measurable.comp predictable_fst)
  have he := ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration) (μ := E.ground.μ)
    ((Lp.stronglyMeasurable (deterministicLp (μ := E.ground.μ)
      (ℱ := E.ground.filtration) E.horizon (f j))).measurableSet_eq_fun hf)
    (coeFn_deterministicLp E.horizon (f j))
  filter_upwards [hdet j, he] with ω h1 h2
  filter_upwards [h1, h2] with s hs1 hs2
  exact hs1.trans hs2.symm

/-- Matched deterministic loading in one coordinate identifies that coordinate's
own innovations. Other coordinates may have arbitrary adapted loadings. -/
theorem ownPath_matched_coordinate (E' : StateExperiment Ω N n T Λ J)
    (hg : E'.ground = E.ground) (hH : E'.horizon = E.horizon)
    (c : CoordinateIndex (Fin N) n T Λ)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (E.horizon : ℝ))))
    (h0 : ∀ j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.ownLoading ω s c j = f j (s : ℝ))
    (h1 : ∀ j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E'.ownLoading ω s c j = f j (s : ℝ)) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t, E'.ownPath t ω c = E.ownPath t ω c := by
  have he0 := E.ownPath_eq_deterministic
  have he1 := E'.ownPath_eq_deterministic
  cases E
  cases E'
  dsimp only at hg hH
  cases hg
  cases hH
  filter_upwards [he0 c f h0, he1 c f h1] with ω hω0 hω1 t
  exact (hω1 t).trans (hω0 t).symm

/-- 23.10, PV20.1.7: on a common ground and horizon, matching deterministic
own loadings give equal own drivers on one probability-one event, for every
coordinate and every time. The two starts and paths need not agree. -/
theorem ownPath_matched_deterministic (E' : StateExperiment Ω N n T Λ J)
    (hg : E'.ground = E.ground) (hH : E'.horizon = E.horizon)
    (f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (E.horizon : ℝ))))
    (h0 : ∀ c j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.ownLoading ω s c j = f c j (s : ℝ))
    (h1 : ∀ c j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E'.ownLoading ω s c j = f c j (s : ℝ)) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t c, E'.ownPath t ω c = E.ownPath t ω c := by
  have he0 := E.ownPath_eq_deterministic
  have he1 := E'.ownPath_eq_deterministic
  cases E
  cases E'
  dsimp only at hg hH
  cases hg
  cases hH
  filter_upwards [ae_all_iff.mpr (fun c ↦ he0 c (f c) (h0 c)),
    ae_all_iff.mpr (fun c ↦ he1 c (f c) (h1 c))] with ω hω0 hω1 t c
  exact (hω1 c t).trans (hω0 c t).symm

/-- Constant amplitude supplies the deterministic own-loading hold, on
every path and at almost every horizon time, regardless of the preparation. -/
theorem ownLoading_constant_deterministic (K : ConstantInstanceNoise E.mind) :
    ∃ f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (E.horizon : ℝ))),
      ∀ E' : StateExperiment Ω N n T Λ J, E'.mind = E.mind →
      ∀ c j, ∀ᵐ ω ∂E.ground.μ,
        ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
          E'.ownLoading ω s c j = f c j (s : ℝ) := by
  let f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (E.horizon : ℝ))) :=
    fun c j ↦ (memLp_const (K.matrix c j)).toLp (fun _ ↦ K.matrix c j)
  refine ⟨f, fun E' hm c j ↦ Filter.Eventually.of_forall fun ω ↦ ?_⟩
  have he := (time_coe_preserving E.horizon).quasiMeasurePreserving.ae
    ((memLp_const (K.matrix c j) : MemLp (fun _ : ℝ ↦ K.matrix c j) 2
      (volume.restrict (Ioc (0 : ℝ) (E.horizon : ℝ)))).coeFn_toLp)
  filter_upwards [he] with s hs
  change E'.mind.amplitude _ c j = f c j (s : ℝ)
  rw [hm, K.constant]
  exact hs.symm

end StateExperiment
end
end MindFormal
