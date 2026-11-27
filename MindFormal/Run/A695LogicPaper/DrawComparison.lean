import MindFormal.Run.A695LogicPaper.DrawSource
import MindFormal.Run.A695LogicPaper.DrawActivity
import MindFormal.Tools.A695LogicPaper.DrawPair

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The comparison filter is the original pair's activity innovation on
its actual stopping window. The loading is required only while that display
is present, and all information before the cut remains untouched. -/
theorem native_comparison (E : StateExperiment Ω N n T Λ J)
    (i j : Fin N)
    (ci cj : J) (hcc : ci≠cj) (ν σ : ℝ)
    (hν : ∀ ω,(E.supportHistory ω).data.activity.ν=ν)
    {G : ℝ}
    (hrow : ∀ k ∈ ({i,j} : Finset (Fin N)),∀ z ∈ instanceArgumentDomain,
      ∑ d,(E.mind.amplitude z (.inr (.inl k)) d)^2 ≤ G^2)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hloadi : ∀ ω ∈ A,∀ s ∈ Ioc (τ ω) (τ ω+1),∀ d,
      E.ownLoading ω s (.inr (.inl i)) d=if d=ci then σ else 0)
    (hloadj : ∀ ω ∈ A,∀ s ∈ Ioc (τ ω) (τ ω+1),∀ d,
      E.ownLoading ω s (.inr (.inl j)) d=if d=cj then σ else 0) :
    ∀ᵐ ω ∂E.ground.μ,ω ∈ A →
      E.own.data.toPhysicalNoiseData.Good ω →
      activityFilter (E.supportHistory ω) (τ ω) i 1-
        activityFilter (E.supportHistory ω) (τ ω) j 1=
        freshContrast E.ground.brownian τ (contrastRow ci cj) ν (Real.sqrt 2*σ) 1 ω := by
  have hi := window_source_increment E (.inr (.inl i))
    (hrow i (by simp)) (fun d ↦ if d=ci then σ else 0) hτ 1 hH hA hloadi
  have hj := window_source_increment E (.inr (.inl j))
    (hrow j (by simp)) (fun d ↦ if d=cj then σ else 0) hτ 1 hH hA hloadj
  have hc : ∀ᵐ ω ∂E.ground.μ,∀ d,Continuous (fun s ↦ E.ground.brownian d s ω) :=
    ae_all_iff.mpr fun d ↦ (E.bridge.brownian.brownian d).cont
  filter_upwards [hi,hj,hc] with ω hi hj hc hω hg
  let ξ (k : Fin N) (s : ℝ) :=
    (E.supportHistory ω).driver ((τ ω : ℝ)+s).toNNReal (.inr (.inl k))-
      (E.supportHistory ω).driver (τ ω) (.inr (.inl k))
  have hei (t : ℝ≥0) (ht : t ≤ 1) :
      ξ i t=σ*(BrownianFiltration.futureAt E.ground.brownian τ ω ci t) := by
    dsimp [ξ]
    rw [show ((τ ω : ℝ)+(t : ℝ)).toNNReal=τ ω+t from by
      rw [← NNReal.coe_add,Real.toNNReal_coe],
      E.own_driver_eq hg,E.own_driver_eq hg,hi hω t ht]
    simp [BrownianFiltration.futureAt,BrownianFiltration.future]
  have hej (t : ℝ≥0) (ht : t ≤ 1) :
      ξ j t=σ*(BrownianFiltration.futureAt E.ground.brownian τ ω cj t) := by
    dsimp [ξ]
    rw [show ((τ ω : ℝ)+(t : ℝ)).toNNReal=τ ω+t from by
      rw [← NNReal.coe_add,Real.toNNReal_coe],
      E.own_driver_eq hg,E.own_driver_eq hg,hj hω t ht]
    simp [BrownianFiltration.futureAt,BrownianFiltration.future]
  have hf (d : J) : Continuous (BrownianFiltration.futureAt E.ground.brownian τ ω d) := by
    change Continuous (fun t : ℝ≥0 ↦ E.ground.brownian d (τ ω+t) ω-
      E.ground.brownian d (τ ω) ω)
    exact ((hc d).comp (continuous_const.add continuous_id)).sub continuous_const
  have hp := filteredSource_pair ci cj hcc ν σ 1
    (BrownianFiltration.futureAt E.ground.brownian τ ω) hf
  simp only [BrownianFiltration.futureAt,BrownianFiltration.future,add_zero,sub_self,
    sub_zero,NNReal.coe_one] at hp
  have hξ (k : Fin N) : Continuous (ξ k) := by dsimp [ξ]; fun_prop
  have hii : IntervalIntegrable
      (fun s ↦ Real.exp (-ν*(1-s))*ν*ξ i s) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hijj : IntervalIntegrable
      (fun s ↦ Real.exp (-ν*(1-s))*ν*ξ j s) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [activityFilter,hν,Real.toNNReal_coe]
  change ξ i 1-(∫ s in (0 : ℝ)..1,Real.exp (-ν*(1-s))*ν*ξ i s)-
    (ξ j 1-(∫ s in (0 : ℝ)..1,Real.exp (-ν*(1-s))*ν*ξ j s))=_
  · simp only [freshContrast,BrownianFiltration.futureAt]
    rw [hp]
    have hi1 := hei 1 le_rfl
    have hj1 := hej 1 le_rfl
    have he : ξ i 1-ξ j 1=σ*(E.ground.brownian ci (τ ω+1) ω-
        E.ground.brownian ci (τ ω) ω-
        (E.ground.brownian cj (τ ω+1) ω-E.ground.brownian cj (τ ω) ω)) := by
      dsimp [BrownianFiltration.futureAt,BrownianFiltration.future] at hi1 hj1
      rw [hi1,hj1]
      ring
    have hint : (∫ s in (0 : ℝ)..1,Real.exp (-ν*(1-s))*ν*ξ i s)-
        (∫ s in (0 : ℝ)..1,Real.exp (-ν*(1-s))*ν*ξ j s)=
        ∫ s in (0 : ℝ)..1,Real.exp (-ν*(1-s))*ν*
          (σ*(E.ground.brownian ci (τ ω+s.toNNReal) ω-E.ground.brownian ci (τ ω) ω-
            (E.ground.brownian cj (τ ω+s.toNNReal) ω-
              E.ground.brownian cj (τ ω) ω))) := by
      rw [← intervalIntegral.integral_sub hii hijj]
      apply intervalIntegral.integral_congr
      intro s hs
      have hsI : s ∈ Icc (0 : ℝ) 1 := by
        simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
      have hs0 : 0 ≤ s := hsI.1
      have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr hsI.2
      have hi2 := hei s.toNNReal hs1
      have hj2 := hej s.toNNReal hs1
      rw [Real.coe_toNNReal _ hs0] at hi2 hj2
      dsimp [BrownianFiltration.futureAt,BrownianFiltration.future] at hi2 hj2
      dsimp only
      rw [hi2,hj2]
      ring
    linarith

end
end MindFormal.A695LogicPaper.PrivatePaper
