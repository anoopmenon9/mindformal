import MindFormal.Example.A617Judgment.FiveCertificate
import MindFormal.Example.A617Judgment.FiveActive
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration FiveContent
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : FiveContent.Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 15.9.48; L620. P: the printed usual original forty-source Brownian
filtration. H: J15's five sensed contents, two unequal value rates, nonconstant
positive gain, both complete II terms, all III kinds, D4, zero activity floor,
unbounded signed W/v and strict-past native-act returns are instantiated.
C: an all-time constructed complete experiment and one F1 event of mass at
least 1-80 exp(-100), with the full state box and every-time/content likelihood
error, actual IV/V calendars at 0,.2,.4 and 0,.25,.5, both changing input cells,
and the evaluated final contrast >.389089. The full original pool is retained.
The source's residuals are positive in both open cells and the quarter return
strictly increases actual gain at the same continuous state. No acquisition,
mean-zero, successful event, clock winner or desired path is assumed. -/
@[clause "15.9" 48]
theorem result_15_9_48_L620
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : FiveContent.Native hB, ∃ L : r.Regulator, ∃ good : Set Ω,
      MeasurableSet good ∧ 1-80*Real.exp (-100:ℝ) ≤ μ.real good ∧
      80*Real.exp (-100:ℝ) < (3:ℝ)/10^42 ∧
      ∀ ω ∈ good, FiveContent.Certificate L ω ∧
        (∀ t ≤ (1 / 2:ℝ≥0), ∀ k : Fin 3, k = 1 ∨ k = 2 → ∀ b,
          2667 / 10000 < assembledResidual FiveContent.mind.drift
            (inputVector k) ((actual L).path () t ω) () b) ∧
        FiveContent.gain (fun a b ↦ |assembledResidual FiveContent.mind.drift
          (inputVector 1) ((actual L).path () (1 / 4) ω) a b|) <
        FiveContent.gain (fun a b ↦ |assembledResidual FiveContent.mind.drift
          (inputVector 2) ((actual L).path () (1 / 4) ω) a b|) := by
  obtain ⟨r,L,good,hm,hp,hg⟩ := FiveContent.exists_certificate (hB := hB) hnull
  refine ⟨r,L,good,hm,hp,FiveContent.failure_numeric,?_⟩
  intro ω hω
  have hc := hg ω hω
  refine ⟨hc,?_,?_⟩
  · intro t ht k hk b
    exact FiveContent.residual_positive (hc.2.1 t ht) k hk b
  · apply FiveContent.gain_step
    exact hc.2.1 (1 / 4) (by exact_mod_cast (show (1:ℝ)/4 ≤ 1/2 by norm_num))

end
end MindFormal.A617Judgment
