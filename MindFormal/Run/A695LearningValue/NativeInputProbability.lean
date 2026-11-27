import MindFormal.Run.A695LearningValue.NativeInputChange
import MindFormal.Tools.A695LearningValue.ProbabilityStability

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory AccessibleOutcome
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ}
  {T Λ : Type*} [Fintype T] [Fintype Λ]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) (Noisy N n T)}

/-- Every closed or measurable native path event pays the finite-box
failure and the original-source change-of-measure price. -/
theorem native_input_probability (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩)
    [IsProbabilityMeasure S.μ]
    {B : Noisy N n T → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration S.μ S.filtration B)
    (F : FinitePathSystem N n T Λ (Noisy N n T)) (H : ℝ≥0)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u v : ℝ≥0 → Fin N → ℝ) (hum : Measurable u) (hvm : Measurable v)
    (hd : S.data = F.data) (hs : ∀ ω, S.start ω = F.start)
    (hp : S.pause = F.pause) (hr : S.reads = F.reads)
    (hu : ∀ t h, F.program.read ((t : ℝ≥0), h) = u t)
    (hv : ∀ᵐ ω ∂S.μ, ∀ t h, (S.globalData ω).read (t : ℝ≥0) h = v t)
    (hU : ∀ t, ‖u t‖ ≤ U ∧ ‖v t‖ ≤ U)
    (hload : ∀ z : Noisy N n T → ℝ, ∀ c,
      (∑ j, F.matrix c j*z j)=fullLoading (Λ := Λ) L z c)
    (hdriver : ∀ᵐ ω ∂S.μ, ∀ t ≤ H,
      (S.globalData ω).driver t=fullLoading L (fun j ↦ B j t ω))
    (D : Set ℝ≥0) (hD : MeasurableSet D) (heq : ∀ t ∉ D, u t=v t)
    (δ : ℝ) (hδ : 0 < δ) (A : Set C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ))
    (hA : MeasurableSet A) :
    S.μ.real {ω | physicalPathValue (F.path H (sourcePaths hB H ω)) ∈ A} ≤
      S.μ.real {ω | nativeCompactPath (S.globalData ω) H ∈ A}+
      S.μ.real {ω | (R : ℝ)<‖nativeCompactPath (S.globalData ω) H‖}+
      (δ+(Real.exp ((Fintype.card (Noisy N n T) : ℝ)*
        (inputControlBound S.data S.regular L U R)^2*
        timeMeasure.real (D ∩ Ioc 0 H))-1)/δ) := by
  obtain ⟨Q,hQ,hQμ,W,hm,hl,hxy,hprice⟩ :=
    native_input_change S hB F H L U R u v hum hvm hd hs hp hr hu hv hU
      hload hdriver D hD heq
  let := hQ
  let f := fun w ↦ physicalPathValue (F.path H w)
  have hf : Measurable f := (measurable_physicalPathValue _).comp (F.measurable H)
  have hp' := hprice δ hδ ((f ∘ W) ⁻¹' A) (hA.preimage (hf.comp hm))
  exact identDistrib_transfer_upper (hl.comp hf) hA
    {ω | (R : ℝ)<‖nativeCompactPath (S.globalData ω) H‖}
    (by
      filter_upwards [hxy] with ω hω hn
      exact hω (le_of_not_gt hn)) hp'

end
end MindFormal.A695LearningValue
