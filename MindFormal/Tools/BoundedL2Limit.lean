import MindFormal.Tools.ItoRiemannStieltjes
set_option linter.style.header false

/-! Bounded almost-everywhere stabilization in the predictable L² space. This permits the
native truncation levels to define one true integral when the actual row is bounded. -/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- An eventually constant sequence has the indicated `limUnder` value. -/
theorem limUnder_eq_of_eventually_eq {α : Type*} [TopologicalSpace α] [T2Space α]
    [Nonempty α] {f : ℕ → α} {a : α} (h : ∀ᶠ k in atTop, f k = a) :
    limUnder atTop f = a := by
  have he : f =ᶠ[atTop] fun _ ↦ a := h
  exact (tendsto_const_nhds.congr' he.symm).limUnder_eq

/-- Uniformly bounded L² classes that stabilize almost everywhere converge in L² to the
measurable pointwise limit. No path continuity or rate of stabilization is required. -/
theorem bounded_stabilizing_L2_limit {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] (f : ℕ → Lp ℝ 2 ν) {C : ℝ}
    (hb : ∀ k, ∀ᵐ z ∂ν, ‖f k z‖ ≤ C)
    (hs : ∀ᵐ z ∂ν, ∃ k, ∀ m, k ≤ m → f m z = f k z) :
    ∃ g : Lp ℝ 2 ν,
      (g =ᵐ[ν] fun z ↦ limUnder atTop (fun k ↦ f k z)) ∧
      Tendsto f atTop (𝓝 g) ∧ ∀ᵐ z ∂ν, ‖g z‖ ≤ C := by
  let g : α → ℝ := fun z ↦ limUnder atTop (fun k ↦ f k z)
  have hg : StronglyMeasurable g :=
    StronglyMeasurable.limUnder (fun k ↦ Lp.stronglyMeasurable (f k))
  have hgb : ∀ᵐ z ∂ν, ‖g z‖ ≤ C := by
    filter_upwards [hs, ae_all_iff.mpr hb] with z ⟨k, hk⟩ hbz
    have he : g z = f k z := limUnder_eq_of_eventually_eq
      (eventually_atTop.2 ⟨k, hk⟩)
    rw [he]
    exact hbz k
  have hgm : MemLp g 2 ν := MemLp.of_bound hg.aestronglyMeasurable C hgb
  refine ⟨hgm.toLp g, hgm.coeFn_toLp, ?_, ?_⟩
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    refine MathFin.tendsto_eLpNorm_sub_of_dominated_convergence
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun _ : α ↦ C)
      (fun k ↦ Lp.aestronglyMeasurable (f k)) (memLp_const C) hb ?_
    filter_upwards [hs, hgm.coeFn_toLp] with z ⟨k, hk⟩ hz
    rw [hz]
    have he : g z = f k z := limUnder_eq_of_eventually_eq (eventually_atTop.2 ⟨k, hk⟩)
    rw [he]
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun m hm ↦ (hk m hm).symm⟩)
  · filter_upwards [hgm.coeFn_toLp, hgb] with z hz hbz
    rw [hz]
    exact hbz

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- Convergence of each joint predictable integrand in L² gives convergence in probability
of the continuous integral at every time, on the same common filtration. -/
theorem itoVecCont_tendstoInMeasure [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : ℕ → J → Lp ℝ 2 (predMeasure ℱ μ T))
    (g : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (hf : ∀ j, Tendsto (fun k ↦ f k j) atTop (𝓝 (g j))) (t : ℝ≥0) :
    TendstoInMeasure μ (fun k ↦ itoVecCont B T (f k) t) atTop (itoVecCont B T g t) := by
  have hLp : Tendsto (fun k ↦ ∑ j, itoAt hB j T (min t T) (f k j)) atTop
      (𝓝 (∑ j, itoAt hB j T (min t T) (g j))) :=
    tendsto_finsetSum _ (fun j _ ↦ ((itoAt hB j T (min t T)).continuous.tendsto _).comp (hf j))
  have h := tendstoInMeasure_of_tendsto_Lp hLp
  refine h.congr (fun k ↦ ?_) ?_
  · exact (Lp.coeFn_fun_finsetSum _ _).trans ((itoVecCont_spec hB T (f k)).2.2.2 t).symm
  · exact (Lp.coeFn_fun_finsetSum _ _).trans ((itoVecCont_spec hB T g).2.2.2 t).symm

/-- The converse Fubini transfer for a predictable property on the horizon. -/
theorem ae_predMeasure_of_ae_horizon [SFinite μ] (T : ℝ≥0) {P : ℝ≥0 × Ω → Prop}
    (hP : MeasurableSet[ℱ.predictable] {z | P z})
    (h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T T, P (s, ω)) :
    ∀ᵐ z ∂predMeasure ℱ μ T, P z := by
  apply ae_iff.mpr
  rw [predMeasure, trim_measurableSet_eq _
    (show MeasurableSet[ℱ.predictable] {z | ¬P z} from hP.compl)]
  have hp : MeasurableSet {z : ℝ≥0 × Ω | P z} :=
    ℱ.predictable_le_prod _ hP
  have hprod : ∀ᵐ z ∂(MathFin.ItoIntegralCLM.timeMeasure_T T).prod μ, P z :=
    (Measure.ae_prod_iff_ae_ae hp).mpr ((Measure.ae_ae_comm hp).mpr h)
  exact ae_iff.mp hprod

end ItoFiltration
end
end MindFormal
