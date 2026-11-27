import MindFormal.Chapters.Ch16.A695LogicPaper.DrawRows
import MindFormal.Run.A695LogicPaper.DrawComparison

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def activitySource {n : ℕ} (i : Fin (n+4)) : PageFamily.Coord (n+4) := .inr (.inl i)

theorem draw_sources_distinct (n : ℕ) :
    activitySource (2 : Fin (n+4))≠activitySource 1 := by
  intro h
  have he : (2 : Fin (n+4))=1 := by simpa [activitySource] using h
  have hv := congrArg Fin.val he
  norm_num [Nat.mod_eq_of_lt (by omega : 1<n+4),
    Nat.mod_eq_of_lt (by omega : 2<n+4)] at hv

def comparison {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (P : EnvelopeParameters n)
    (σs : ℝ) (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (τ : Ω → ℝ≥0) : Ω → ℝ :=
  freshContrast E.ground.brownian τ
    (contrastRow (activitySource (2 : Fin (n+4))) (activitySource 1))
      P.parameters.ν (Real.sqrt 2*σs) 1

def bitScale (ν σs : ℝ) : ℝ := ReflectedOU.chi ν (Real.sqrt 2*σs) 1

theorem bit_scale_pos {ν σs : ℝ} (hν : 0<ν) (hs : 0<σs) : 0<bitScale ν σs :=
  ReflectedOU.chi_pos hν (mul_pos (by positivity) hs) zero_lt_one

theorem bit_scale_sq {ν σs : ℝ} (hν : 0<ν) :
    bitScale ν σs^2=σs^2/ν*(1-Real.exp (-2*ν)) := by
  rw [bitScale,ReflectedOU.chi_sq hν zero_le_one,mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω]

theorem comparison_law (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ} (hs : 0<σs)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    HasLaw (comparison n P σs E τ)
      (gaussianReal 0 (bitScale P.parameters.ν σs^2).toNNReal) E.ground.μ ∧
    Indep (MeasurableSpace.comap (comparison n P σs E τ) inferInstance)
      hτ.measurableSpace E.ground.μ := by
  let := E.ground.probability
  have hν : 0<P.parameters.ν := by linarith [P.parameters.ν_lower]
  let ν : ℝ≥0 := ⟨P.parameters.ν,hν.le⟩
  exact freshContrast_law E.bridge.brownian
    (contrastRow (activitySource (2 : Fin (n+4))) (activitySource 1))
    (by rw [contrastRow_norm _ _ (draw_sources_distinct n)]; norm_num)
    (ν := ν) hν (mul_pos (by positivity) hs) hτ 1

/-- Source identity for the actual two activity rows, proved only on the
current Draw sensory window. Positive noise on every other required row
continues throughout the same experiment. -/
theorem comparison_native (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (hmind : E.mind=drawMind P σs)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hinput : ∀ ω ∈ A,∀ s ∈ Ioc (τ ω) (τ ω+1),
      (E.supportHistory ω).input s=sensoryCode n ({1,2} : Finset (Fin (n+4)))) :
    ∀ᵐ ω ∂E.ground.μ,ω ∈ A → E.own.data.toPhysicalNoiseData.Good ω →
      activityFilter (E.supportHistory ω) (τ ω) 2 1-
        activityFilter (E.supportHistory ω) (τ ω) 1 1=comparison n P σs E τ ω := by
  have h12 : (1 : Fin (n+4))≠2 := by
    intro h
    exact draw_sources_distinct n (congrArg activitySource h.symm)
  have hcard : ({1,2} : Finset (Fin (n+4))).card=2 := by simp [h12]
  refine native_comparison E 2 1 (activitySource 2) (activitySource 1)
    (draw_sources_distinct n) P.parameters.ν σs
    (fun ω ↦ by change E.mind.drift.activity.ν=_; rw [hmind]; rfl)
    (G := σs) ?_ hτ hH hA ?_ ?_
  · intro i _ z _
    rw [hmind]
    change (∑ d,(drawMatrix n P.parameters.σ σs z.2.1 (.inr (.inl i)) d)^2) ≤ _
    rw [activity_row_sq]
    exact (sq_le_sq₀ (scale_bounds n P.parameters.σ_pos hs _ _).1.le
      (P.parameters.σ_pos.le.trans hs)).mpr (scale_bounds n P.parameters.σ_pos hs _ _).2
  · intro ω hω s hs0 d
    unfold StateExperiment.ownLoading
    rw [hmind]
    change drawMatrix n P.parameters.σ σs ((E.supportHistory ω).input s)
      (.inr (.inl 2)) d=_
    rw [hinput ω hω s hs0]
    simp [drawMatrix,drawScale,weight_draw n {1,2} hcard,activitySource]
  · intro ω hω s hs0 d
    unfold StateExperiment.ownLoading
    rw [hmind]
    change drawMatrix n P.parameters.σ σs ((E.supportHistory ω).input s)
      (.inr (.inl 1)) d=_
    rw [hinput ω hω s hs0]
    simp [drawMatrix,drawScale,weight_draw n {1,2} hcard,activitySource]

end
end MindFormal.A695LogicPaper.PrivatePaper
