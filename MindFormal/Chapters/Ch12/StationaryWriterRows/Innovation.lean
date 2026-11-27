import MindFormal.Chapters.Ch12.Stationary
set_option linter.style.header false

/-! Exact remaining native leaf for 15.9.20 and 15.14.16.
The installed own driver is obtained from stopped/truncated martingales.
Almost-sure stabilization does not itself justify convergence of means.
What remains at the general printed stationary-moment scope is uniform
integrability (or another valid localization-to-L1 passage) for these native
writer increments. An along-run predictable L2 representation is sufficient,
as proved here, and needs no global amplitude bound. This file does not
claim that the printed stationary/drift moments supply that representation.
Neither unresolved key is tagged by this conditional helper. -/
namespace MindFormal.StationaryWriterRows
noncomputable section
open MeasureTheory ProbabilityTheory Filter ItoFiltration
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem mean_zero_of_loading (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ)
    (f : J → Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (hf : ∀ j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.ownLoading ω s c j = f j (s, ω)) (t : ℝ≥0) :
    Judgment.OwnInnovationMeanZero E t c := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have he : (fun ω ↦ (E.supportHistory ω).driver t c) =ᵐ[E.ground.μ]
      itoVecCont E.ground.brownian E.horizon f t := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
      E.ownPath_eq_integral_of_loading c f hf] with ω hgood hpath
    exact (E.own_driver_eq hgood t c).trans (hpath t)
  have hm := itoVecCont_martingale hB E.horizon f
  refine ⟨(hm.integrable t).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  have h := hm.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  simp only [setIntegral_univ] at h
  rw [← h]
  simp only [(itoVecCont_spec hB E.horizon _).2.1, integral_zero]

end
end MindFormal.StationaryWriterRows
