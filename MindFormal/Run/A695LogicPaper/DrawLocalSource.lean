import MindFormal.Run.RestartedExcursion
import MindFormal.Tools.StoppedWindow
import MindFormal.Tools.IntegralPathAgreement

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Original-source identification requires loading constancy only on the
actual entering event and window. Surviving construction levels remove any
bound on the instance's amplitude outside that window. -/
theorem window_source_increment_local (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ) (a : J → ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (h : ℝ≥0) (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+h≤E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hload : ∀ ω∈A,∀ s∈Ioc (τ ω) (τ ω+h),∀ j,E.ownLoading ω s c j=a j) :
    ∀ᵐ ω ∂E.ground.μ,ω∈A → ∀ t≤h,
      E.ownPath (τ ω+t) ω c-E.ownPath (τ ω) ω c=
        ∑ j,a j*(E.ground.brownian j (τ ω+t) ω-E.ground.brownian j (τ ω) ω) := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  let hυ := isStoppingTime_add_const hτ h
  let f (k : ℕ) := E.levelRow k c
  let g := fun j ↦ constRow (ℱ := E.ground.filtration) (μ := E.ground.μ) E.horizon (a j)
  let wf (k : ℕ) := eventWindowLoading hτ hυ hA (f k)
  let wg := eventWindowLoading hτ hυ hA g
  have hrepr (k : ℕ) : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,∀ j,
        (wf k j-wg j) (s,ω)=wf k j (s,ω)-wg j (s,ω) := by
    apply ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration)
      (P := fun z ↦ ∀ j,(wf k j-wg j) z=wf k j z-wg j z)
    · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦ (Lp.stronglyMeasurable _).measurableSet_eq_fun
        ((Lp.stronglyMeasurable _).sub (Lp.stronglyMeasurable _))
    · exact ae_all_iff.mpr fun j ↦ Lp.coeFn_sub _ _
  have hconst : ∀ j,∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,g j (s,ω)=a j := by
    intro j
    exact ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration)
      ((Lp.stronglyMeasurable _).measurableSet_eq_fun stronglyMeasurable_const)
      (coeFn_constRow E.horizon (a j))
  have hlev (k : ℕ) : ∀ᵐ ω ∂E.ground.μ,∀ t,
      (E.level k).toNoise.noise.driverPath t ω c=
        itoVecCont E.ground.brownian E.horizon (f k) t ω := by
    have := (E.level k).toNoise.ground.probability
    exact ((E.level k).toNoise.noise.toStateNoise.driverPath_ae).mono fun _ he t ↦ he t c
  filter_upwards [E.ownPath_eq,E.ownPath_ae_level,
    ae_all_iff.mpr (fun k ↦
      itoVecCont_eventWindow hB (f k) hτ hυ (stoppingTime_le_add _ h) hA),
    itoVecCont_eventWindow hB g hτ hυ (stoppingTime_le_add _ h) hA,
    itoVecCont_constRow hB E.horizon a,
    ae_all_iff.mpr (fun k ↦ itoVecCont_eq_of_sub_zero hB E.horizon (wf k) wg),
    ae_all_iff.mpr hrepr,
    ae_all_iff.mpr (fun k ↦ ae_eventWindowLoading_time (f k) hτ hυ hA),
    ae_eventWindowLoading_time g hτ hυ hA,
    ae_all_iff.mpr (fun j ↦ E.levelRow_own_ae c j),
    ae_all_iff.mpr hconst,hH,ae_all_iff.mpr hlev]
      with ω hown ⟨k,hk⟩ hwf hwg hg he hr hf hgc hn hc hhor hl hω t ht
  have hi := he k (τ ω+t) (by
    filter_upwards [hr k,hf k,hgc,
      ae_all_iff.mpr (fun j ↦ hn j k hk),ae_all_iff.mpr hc]
      with s hs hfs hgs hns hcs _ j
    rw [hs j,hfs j,hgs j]
    by_cases hh : ω∈A ∧ (τ ω : WithTop ℝ≥0)<s ∧
        (s : WithTop ℝ≥0)≤(τ ω : WithTop ℝ≥0)+h
    · rw [ite_eq_left hh,ite_eq_left hh,hns j,hload ω hω s
        ⟨WithTop.coe_lt_coe.mp hh.2.1,by exact_mod_cast hh.2.2⟩ j,hcs j,sub_self]
    · rw [ite_eq_right hh,ite_eq_right hh,sub_self])
  rw [hwf k (τ ω+t),hwg (τ ω+t),Set.indicator_of_mem hω,Set.indicator_of_mem hω] at hi
  have hle : τ ω+t≤τ ω+h := add_le_add le_rfl ht
  have hstart : τ ω≤τ ω+t := le_self_add
  have htime : τ ω+t≤E.horizon := hle.trans hhor
  have hτH : τ ω≤E.horizon := hstart.trans htime
  have hcoe (s : ℝ≥0) : (s : WithTop ℝ≥0).untopA=s := rfl
  have hlew : ((τ ω+t : ℝ≥0) : WithTop ℝ≥0)≤(τ ω : WithTop ℝ≥0)+h := by
    exact_mod_cast hle
  simp only [stoppedProcess,min_eq_left hlew,
    min_eq_right (WithTop.coe_le_coe.mpr hstart),hcoe] at hi
  rw [← hl k (τ ω+t),← hl k (τ ω),← hown k hk (τ ω+t) c,← hown k hk (τ ω) c,
    hg (τ ω+t),hg (τ ω),min_eq_left htime,min_eq_left hτH] at hi
  simpa only [← Finset.sum_sub_distrib,← mul_sub,sub_sub_sub_cancel_right] using hi

end
end MindFormal.A695LogicPaper.PrivatePaper
