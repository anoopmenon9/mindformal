import MindFormal.Run.RangedIntegral
set_option linter.style.header false

/-! Weighted innovations and their means on the global innovation at declared ranges. -/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal InnerProductSpace
open ItoFiltration

namespace StateMindData
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-- The weighted pathwise innovation of the global run at declared ranges. -/
def globalParts (c : CoordinateIndex (Fin N) n T Λ) (w v : ℝ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  w t ω * M.globalInnovation t ω c -
    ∫ s in (0 : ℝ)..(t : ℝ), M.globalInnovation s.toNNReal ω c * v s ω

/-- **02.20.6–8, 04.26.2–4: native weighted integration by parts after removing
truncation.** A bounded row on the full argument space and a bounded predictable C¹ factor
give the actual
weighted integral at all horizon times on one event of probability one. -/
theorem globalParts_eq_integral {Ga Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ Ga)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ G ^ 2)
    (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable M.filtration (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 M.horizon, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂M.μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (M.horizon : ℝ)))
    (hd : ∀ᵐ ω ∂M.μ, ∀ x ∈ Icc 0 (M.horizon : ℝ),
      HasDerivAt (fun t ↦ w t ω) (v x ω) x) :
    haveI := M.probability
    ∀ᵐ ω ∂M.μ, ∀ t ≤ M.horizon, M.globalParts c w v t ω =
      itoVecCont M.sources M.horizon
        (fun j ↦ mulWeightOn M.horizon (fun t ↦ w t) hw hC (M.globalRow hG hKa c hrow j)) t ω := by
  have := M.probability
  have hB : BrownianFiltration M.μ M.filtration M.sources :=
    M.brownian
  filter_upwards [M.globalInnovation_eq_integral hG hKa c hrow,
    itoVecCont_mulWeightOn_parts_all hB M.horizon
      w v hw hC hv hd (M.globalRow hG hKa c hrow)] with ω hpath hparts t ht
  rw [hparts t ht, globalParts]
  simp_rw [hpath]

/-- The same native identity at any random horizon time. The pathwise evaluation itself
requires no stopping-time hypothesis. -/
theorem globalParts_eq_integral_randomTime {Ga Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ Ga)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ G ^ 2)
    (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable M.filtration (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 M.horizon, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂M.μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (M.horizon : ℝ)))
    (hd : ∀ᵐ ω ∂M.μ, ∀ x ∈ Icc 0 (M.horizon : ℝ),
      HasDerivAt (fun t ↦ w t ω) (v x ω) x)
    (τ : Ω → ℝ≥0) (hτ : ∀ᵐ ω ∂M.μ, τ ω ≤ M.horizon) :
    haveI := M.probability
    (fun ω ↦ M.globalParts c w v (τ ω) ω) =ᵐ[M.μ] fun ω ↦
      itoVecCont M.sources M.horizon
        (fun j ↦ mulWeightOn M.horizon (fun t ↦ w t) hw hC
          (M.globalRow hG hKa c hrow j)) (τ ω) ω := by
  have := M.probability
  filter_upwards [M.globalParts_eq_integral hG hKa c hrow w v hw hC hv hd, hτ] with ω h hτ'
  exact h _ hτ'

/-- **02.20.6–7: the native weighted innovation is integrable and has zero mean.**
The factor may be random and adapted; its terminal product is kept inside the exact
integration-by-parts expression. The time in this expectation is deterministic. -/
theorem globalParts_mean {Ga Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ Ga)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ G ^ 2)
    (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable M.filtration (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 M.horizon, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂M.μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (M.horizon : ℝ)))
    (hd : ∀ᵐ ω ∂M.μ, ∀ x ∈ Icc 0 (M.horizon : ℝ),
      HasDerivAt (fun t ↦ w t ω) (v x ω) x) (t : ℝ≥0) (ht : t ≤ M.horizon) :
    Integrable (M.globalParts c w v t) M.μ ∧
      ∫ ω, M.globalParts c w v t ω ∂M.μ = 0 := by
  have := M.probability
  have hB : BrownianFiltration M.μ M.filtration M.sources :=
    M.brownian
  let f := fun j ↦ mulWeightOn M.horizon (fun t ↦ w t) hw hC (M.globalRow hG hKa c hrow j)
  have he := (M.globalParts_eq_integral hG hKa c hrow w v hw hC hv hd).mono fun _ h ↦ h t ht
  have hm := itoVecCont_martingale hB M.horizon f
  refine ⟨(hm.integrable t).congr (EventuallyEq.symm he), ?_⟩
  rw [integral_congr_ae he]
  have h := hm.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  simp only [setIntegral_univ] at h
  rw [← h]
  simp only [(itoVecCont_spec hB M.horizon f).2.1, integral_zero]

/-- The exact terminal second moment of the native weighted innovation is the sum of
the squared predictable L² norms of its actual weighted loading entries. -/
theorem globalParts_isometry {Ga Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ Ga)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ G ^ 2)
    (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable M.filtration (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 M.horizon, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂M.μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (M.horizon : ℝ)))
    (hd : ∀ᵐ ω ∂M.μ, ∀ x ∈ Icc 0 (M.horizon : ℝ),
      HasDerivAt (fun t ↦ w t ω) (v x ω) x) :
    (∫ ω, M.globalParts c w v M.horizon ω ^ 2 ∂M.μ) =
      ∑ j, ‖mulWeightOn M.horizon (fun t ↦ w t) hw hC (M.globalRow hG hKa c hrow j)‖ ^ 2 := by
  have := M.probability
  have hB : BrownianFiltration M.μ M.filtration M.sources :=
    M.brownian
  let f := fun j ↦ mulWeightOn M.horizon (fun t ↦ w t) hw hC (M.globalRow hG hKa c hrow j)
  have he := (M.globalParts_eq_integral hG hKa c hrow w v hw hC hv hd).mono fun _ h ↦ h _ le_rfl
  have hver : itoVecCont M.sources M.horizon f M.horizon =ᵐ[M.μ]
      ⇑(itoVec hB M.horizon f) := by
    simpa only [min_self, itoVec, ito] using
      ((itoVecCont_spec hB M.horizon f).2.2.2 M.horizon).trans
        (Lp.coeFn_fun_finsetSum _ _).symm
  calc
    _ = ∫ ω, (itoVec hB M.horizon f ω) ^ 2 ∂M.μ :=
      integral_congr_ae ((EventuallyEq.trans he hver).mono fun _ h ↦ congrArg (fun x : ℝ ↦ x ^ 2) h)
    _ = ‖itoVec hB M.horizon f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = _ := itoVec_norm_sq hB M.horizon f

end StateMindData
end
end MindFormal
