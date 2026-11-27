import MindFormal.Run.A695LearningValue.NativeInputTrade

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

/-- A deterministic input perturbation of a native run can be coupled
under an equivalent measure with its corrected original sources. The two
complete native paths agree in a finite state box, and every measurable
event pays a bound that tends to zero with the input's time support. The
uniform coefficient bound depends only on the old data and the two radii. -/
theorem native_input_change (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩)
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
    (D : Set ℝ≥0) (hD : MeasurableSet D) (heq : ∀ t ∉ D, u t=v t) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ S.μ ∧ S.μ ≪ Q) ∧
      ∃ W : Ω → CompactSources H (Noisy N n T),
        Measurable W ∧ IdentDistrib W (sourcePaths hB H) Q S.μ ∧
        (∀ᵐ ω ∂S.μ, ‖nativeCompactPath (S.globalData ω) H‖ ≤ R →
          nativeCompactPath (S.globalData ω) H=physicalPathValue (F.path H (W ω))) ∧
        ∀ δ : ℝ, 0 < δ → ∀ A : Set Ω, MeasurableSet A →
          |Q.real A-S.μ.real A| ≤ δ+
            (Real.exp ((Fintype.card (Noisy N n T) : ℝ)*
              (inputControlBound S.data S.regular L U R)^2*
              timeMeasure.real (D ∩ Ioc 0 H))-1)/δ := by
  let c := fun t ω ↦ globalInputControl (S.globalData ω) L U R u v t
  let K := inputControlBound S.data S.regular L U R
  have hc : Progressive S.filtration c :=
    clippedInputControl_progressive S.filtration S.data S.regular L U R u v hum hvm
      (fun t ω ↦ (S.globalData ω).pulse t)
      (fun t ω ↦ ((S.globalData ω).path t).val)
      (physical_pulse_progressive S) (physical_state_progressive S)
  have hK : ∀ t ω, ‖c t ω‖ ≤ K := fun t ω ↦
    inputControlBound_spec S.data S.regular L U R (u t) (v t)
      ((S.globalData ω).pulse t) ((S.globalData ω).path t).val
  obtain ⟨Q,hQ,hQμ,W,hm,hl,hw,hprice⟩ :=
    progressive_change_price hB hc K hK H D hD (by
      intro t ht ω
      dsimp only [c,globalInputControl]
      rw [heq t ht]
      exact clippedInputControl_zero _ _ _ _ _ _ _)
  refine ⟨Q,hQ,hQμ,W,hm,hl,?_,hprice⟩
  have hb0 : ∀ᵐ ω ∂S.μ, ∀ j, B j 0 ω=0 :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).eval_zero_ae_eq_zero
  filter_upwards [hv,hdriver,hw,hb0] with ω hworld hdr hcorr hb hR
  exact (global_input_trade (S.globalData ω) F H L U R u v hd (hs ω) hp hr
    hu hworld hU hload (fun j t ↦ B j t ω) hb hdr (W ω) hcorr
    (progressive_real_integrable hc K hK H ω) hR).2

end
end MindFormal.A695LearningValue
