import MindFormal.Run.A641Practice.Contrast
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

variable {Ω J T Λ : Type*} [MeasurableSpace Ω] {N n : ℕ}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- RD7.1, complete native II, at any actual state of an admitted experiment.
The prediction includes the entire row, gain reads the full III residual,
and the sign is a drift sign rather than monotonicity of a noisy path. -/
@[clause "24.11" 3]
theorem result_24_11_3_L646 (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) (t : ℝ) :
    let G := E.supportHistory ω
    let b := assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j)) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,k))
    b = contrastForcing G i j k t - contrastLoss G i t * contrast G i j k t ∧
    (0 < b ↔ ((1-G.data.β)*actualError G i t+G.data.β*G.x t i) *
      (actualPresence G j t-actualPresence G k t) > G.data.β*G.x t i*contrast G i j k t) := by
  dsimp only
  refine ⟨contrast_drift _ i j k t, ?_⟩
  rw [contrast_drift]
  have hM : 0 < actualGain (E.supportHistory ω) t :=
    E.admission.gain_positive _ (fun _ _ ↦ abs_nonneg _)
  simp only [contrastForcing, contrastLoss]
  constructor <;> intro h <;> nlinarith

/-- One full-measure event supplies the adapted original-source integral,
the exact full-history identity, its pathwise integration-by-parts form,
and the finite 2b price at every time of the specified finite experiment.
No mean-zero assertion is made after multiplication by the random endpoint. -/
def ContrastCertificate (E : StateExperiment Ω N n T Λ J) (i j k : Fin N) : Prop :=
  StronglyAdapted E.ground.filtration (contrastInnovation E i j k) ∧
  ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
    let G := E.supportHistory ω
    contrast G i j k t = Real.exp (-∫ s in (0:ℝ)..(t:ℝ), contrastLoss G i s) *
      (contrast G i j k 0 + (∫ s in (0:ℝ)..(t:ℝ),
        Real.exp (∫ u in (0:ℝ)..s, contrastLoss G i u) * contrastForcing G i j k s) +
          contrastInnovation E i j k t ω) ∧
    Real.exp (-∫ s in (0:ℝ)..(t:ℝ), contrastLoss G i s) * contrastInnovation E i j k t ω =
      contrastNoise G i j k t - ∫ s in (0:ℝ)..(t:ℝ),
        doseKernel (contrastLoss G i) t s * contrastLoss G i s * contrastNoise G i j k s ∧
    ∀ b : ℝ, (∀ s ∈ Icc (0:ℝ) t, |contrastNoise G i j k s| ≤ b) →
      |Real.exp (-∫ s in (0:ℝ)..(t:ℝ), contrastLoss G i s) *
        contrastInnovation E i j k t ω| ≤ 2*b

theorem contrast_certificate (E : StateExperiment Ω N n T Λ J) (i j k : Fin N) :
    ContrastCertificate E i j k := by
  refine ⟨contrast_innovation_adapted E i j k, ?_⟩
  filter_upwards [native_contrast_accounting E i j k, native_contrast_noise_parts E i j k,
    native_contrast_noise_bound E i j k] with ω ha hp hb t ht
  exact ⟨ha t ht,hp t ht,hb t ht⟩

/-- RD7.2 with every native writer, trace, value, mode and return retained.
The only excursion hypothesis is the printed finite pathwise allowance. -/
@[clause "24.11" 4]
theorem result_24_11_4_L646 (E : StateExperiment Ω N n T Λ J) (i j k : Fin N) :
    ContrastCertificate E i j k := contrast_certificate E i j k

/-- CA7 uses the adapted forward integral of the original contrast loading.
The future-dose kernel occurs only in the ordinary by-parts integral. -/
@[clause "24.17" 30]
theorem result_24_17_30_L646 (E : StateExperiment Ω N n T Λ J) (i j k : Fin N) :
    ContrastCertificate E i j k := contrast_certificate E i j k

/-- RD7.3: instantaneous attention comparison at the same full native state
and input. III, trace velocity and gain are unchanged at this instant;
the formula retains the complete prediction in both relation writers. -/
@[clause "24.11" 5]
theorem result_24_11_5_L646 (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : ℝ) (q' : Fin N → ℝ) (i j k : Fin N) :
    let G := E.supportHistory ω
    (assembledDrift G.data (G.input t) q' (G.state t) (.inl (i,j)) -
      assembledDrift G.data (G.input t) q' (G.state t) (.inl (i,k))) -
    (assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j)) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,k))) =
    (1-G.data.β) * actualGain G t *
      (G.data.drive (G.input t i) (q' i) (mindValue (G.state t) i) -
        G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)) *
      (actualPresence G j t - actualPresence G k t) :=
  contrast_focus_difference _ _ _ _ _ i j k

end
end MindFormal.A641Practice
