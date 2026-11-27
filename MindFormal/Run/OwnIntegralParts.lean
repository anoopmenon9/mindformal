import MindFormal.Run.OwnIntegral
set_option linter.style.header false

/-! Weighted innovations and their means on the untruncated mind's own driver. -/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal InnerProductSpace
open ItoFiltration

namespace StateExperiment
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- The weighted pathwise innovation of the untruncated own run. -/
def ownParts (c : CoordinateIndex (Fin N) n T Λ) (w v : ℝ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  w t ω * E.ownPath t ω c -
    ∫ s in (0 : ℝ)..(t : ℝ), E.ownPath s.toNNReal ω c * v s ω

/-- **02.20.6–8, 04.26.2–4: native weighted integration by parts after removing
truncation.** A bounded instance row and a bounded predictable C¹ factor give the actual
weighted integral at all horizon times on one event of probability one. -/
theorem ownParts_eq_integral (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2)
    (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable E.ground.filtration (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 E.horizon, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂E.ground.μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (E.horizon : ℝ)))
    (hd : ∀ᵐ ω ∂E.ground.μ, ∀ x ∈ Icc 0 (E.horizon : ℝ),
      HasDerivAt (fun t ↦ w t ω) (v x ω) x) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon, E.ownParts c w v t ω =
      itoVecCont E.ground.brownian E.horizon
        (fun j ↦ mulWeightOn E.horizon (fun t ↦ w t) hw hC (E.ownRow c hrow j)) t ω := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  filter_upwards [E.ownPath_eq_integral c hrow,
    itoVecCont_mulWeightOn_parts_all hB E.horizon
      w v hw hC hv hd (E.ownRow c hrow)] with ω hpath hparts t ht
  rw [hparts t ht, ownParts]
  simp_rw [hpath]

/-- The same native identity at any random horizon time. The pathwise evaluation itself
requires no stopping-time hypothesis. -/
theorem ownParts_eq_integral_randomTime (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2)
    (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable E.ground.filtration (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 E.horizon, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂E.ground.μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (E.horizon : ℝ)))
    (hd : ∀ᵐ ω ∂E.ground.μ, ∀ x ∈ Icc 0 (E.horizon : ℝ),
      HasDerivAt (fun t ↦ w t ω) (v x ω) x)
    (τ : Ω → ℝ≥0) (hτ : ∀ᵐ ω ∂E.ground.μ, τ ω ≤ E.horizon) :
    haveI := E.ground.probability
    (fun ω ↦ E.ownParts c w v (τ ω) ω) =ᵐ[E.ground.μ] fun ω ↦
      itoVecCont E.ground.brownian E.horizon
        (fun j ↦ mulWeightOn E.horizon (fun t ↦ w t) hw hC (E.ownRow c hrow j)) (τ ω) ω := by
  have := E.ground.probability
  filter_upwards [E.ownParts_eq_integral c hrow w v hw hC hv hd, hτ] with ω h hτ'
  exact h _ hτ'

/-- **02.20.6–7: the native weighted innovation is integrable and has zero mean.**
The factor may be random and adapted; its terminal product is kept inside the exact
integration-by-parts expression. The time in this expectation is deterministic. -/
theorem ownParts_mean (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2)
    (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable E.ground.filtration (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 E.horizon, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂E.ground.μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (E.horizon : ℝ)))
    (hd : ∀ᵐ ω ∂E.ground.μ, ∀ x ∈ Icc 0 (E.horizon : ℝ),
      HasDerivAt (fun t ↦ w t ω) (v x ω) x) (t : ℝ≥0) (ht : t ≤ E.horizon) :
    Integrable (E.ownParts c w v t) E.ground.μ ∧
      ∫ ω, E.ownParts c w v t ω ∂E.ground.μ = 0 := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  let f := fun j ↦ mulWeightOn E.horizon (fun t ↦ w t) hw hC (E.ownRow c hrow j)
  have he := (E.ownParts_eq_integral c hrow w v hw hC hv hd).mono fun _ h ↦ h t ht
  have hm := itoVecCont_martingale hB E.horizon f
  refine ⟨(hm.integrable t).congr (EventuallyEq.symm he), ?_⟩
  rw [integral_congr_ae he]
  have h := hm.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  simp only [setIntegral_univ] at h
  rw [← h]
  simp only [(itoVecCont_spec hB E.horizon f).2.1, integral_zero]

/-- The exact terminal second moment of the native weighted innovation is the sum of
the squared predictable L² norms of its actual weighted loading entries. -/
theorem ownParts_isometry (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2)
    (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable E.ground.filtration (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 E.horizon, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂E.ground.μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (E.horizon : ℝ)))
    (hd : ∀ᵐ ω ∂E.ground.μ, ∀ x ∈ Icc 0 (E.horizon : ℝ),
      HasDerivAt (fun t ↦ w t ω) (v x ω) x) :
    (∫ ω, E.ownParts c w v E.horizon ω ^ 2 ∂E.ground.μ) =
      ∑ j, ‖mulWeightOn E.horizon (fun t ↦ w t) hw hC (E.ownRow c hrow j)‖ ^ 2 := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  let f := fun j ↦ mulWeightOn E.horizon (fun t ↦ w t) hw hC (E.ownRow c hrow j)
  have he := (E.ownParts_eq_integral c hrow w v hw hC hv hd).mono fun _ h ↦ h _ le_rfl
  have hver : itoVecCont E.ground.brownian E.horizon f E.horizon =ᵐ[E.ground.μ]
      ⇑(itoVec hB E.horizon f) := by
    simpa only [min_self, itoVec, ito] using
      ((itoVecCont_spec hB E.horizon f).2.2.2 E.horizon).trans
        (Lp.coeFn_fun_finsetSum _ _).symm
  calc
    _ = ∫ ω, (itoVec hB E.horizon f ω) ^ 2 ∂E.ground.μ :=
      integral_congr_ae ((EventuallyEq.trans he hver).mono fun _ h ↦ congrArg (fun x : ℝ ↦ x ^ 2) h)
    _ = ‖itoVec hB E.horizon f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = _ := itoVec_norm_sq hB E.horizon f

end StateExperiment
end
end MindFormal
