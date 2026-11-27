import MindFormal.Chapters.Ch12.LeadConfidence.NativeStatistics
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory Judgment
open scoped NNReal ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- OC1.11 and both OC1.2 readings on the original completed native records,
with measurable question labels, external correct key, release and selection.
All native record measurability and integrability are derived. -/
theorem native_completed_statistics (E : StateExperiment Ω N n T Λ J) (R : ℝ≥0)
    (fav riv key : Ω → Fin N) (release : Ω → ℝ)
    (hf : Measurable fav) (hr : Measurable riv) (hk : Measurable key) (hrel : Measurable release)
    (slot : Ω → ℕ) (hs : Measurable slot) (ell : Fin N → ℝ) (band : Set (Fin N))
    (delay : ℝ) (I : Set ℝ) (hI : MeasurableSet I) :
    let D := feeCompleted E R fav riv release slot band delay ∩ (feeRating E R slot ell) ⁻¹' I
    let C := {ω | (feeAnswerRecord E R fav riv release ω).2=Sum.inl (key ω)}
    let Q := feeRating E R slot ell
    ((∫ ω in D,Q ω ∂E.ground.μ)/E.ground.μ.real D-E.ground.μ.real (D ∩ C)/E.ground.μ.real D=
      E.ground.μ.real (D ∩ Cᶜ)/E.ground.μ.real D-(∫ ω in D,1-Q ω ∂E.ground.μ)/E.ground.μ.real D) ∧
    (E.ground.μ D≠0 →
      ((E.ground.μ[|D])[C.indicator (fun _ ↦ (1:ℝ)) | MeasurableSpace.comap Q inferInstance] =ᵐ[E.ground.μ[|D]] Q ↔
        ∀ B, MeasurableSet[MeasurableSpace.comap Q inferInstance] B → 0<(E.ground.μ[|D]).real B →
          (∫ ω in B,Q ω ∂E.ground.μ[|D])/(E.ground.μ[|D]).real B-
            (E.ground.μ[|D]).real (B ∩ C)/(E.ground.μ[|D]).real B=0)) := by
  let := E.ground.probability
  let D := feeCompleted E R fav riv release slot band delay ∩ (feeRating E R slot ell) ⁻¹' I
  let C := {ω | (feeAnswerRecord E R fav riv release ω).2=Sum.inl (key ω)}
  let Q := feeRating E R slot ell
  have hD : MeasurableSet D := (completed_measurable E R fav riv release hf hr hrel slot hs band delay).inter
    ((rating_measurable E R slot hs ell) hI)
  have hC : MeasurableSet C := measurableSet_eq_fun
    (answer_record_measurable E R fav riv release hf hr hrel).snd (measurable_inl.comp hk)
  have hQ := rating_measurable E R slot hs ell
  have hQi := rating_integrable E R slot hs ell
  refine ⟨completed_binary_readings E.ground.μ D C hD hC Q hQi.integrableOn,?_⟩
  intro hp
  apply completed_calibration E.ground.μ D hp Q hQ _ C hC
  rw [ProbabilityTheory.cond]
  exact hQi.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hp)

end
end MindFormal.LeadConfidence
