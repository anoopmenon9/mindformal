import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeFactorParts
import MindFormal.Chapters.Ch05.RetellingOwn
set_option linter.style.header false

/-! Typed F2 application to the difference of the original two native
relation innovations. This is a stochastic-factor prerequisite, not a
full-clause wrapper or a new clause-credit tag. -/
namespace MindFormal.StateExperiment
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration OwnNoiseToolkit

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def detailFunctional (d b c : Fin N) (q : CoordinateIndex (Fin N) n T Λ) : ℝ := by
  classical
  exact (if q = .inl (d,c) then 1 else 0) - (if q = .inl (b,c) then 1 else 0)

variable (E : StateExperiment Ω N n T Λ J)

theorem linearNoise_detail (d b c : Fin N) (t : ℝ≥0) (ω : Ω) :
    E.linearNoise (detailFunctional d b c) t ω =
      E.ownPath t ω (.inl (d,c)) - E.ownPath t ω (.inl (b,c)) := by
  classical
  simp only [linearNoise, detailFunctional, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single (.inl (d,c))] <;> simp_all
  · rw [Finset.sum_eq_single (.inl (b,c))] <;> simp_all

theorem nativeDetailNoise_integral_rep (d b c : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ,
      E.linearNoise (detailFunctional d b c) t.toNNReal ω =
        Retelling.detailNoise (E.supportHistory ω) d b c t := by
  filter_upwards [Retelling.own_noise_ident E d b c d b c] with ω hω t
  rw [E.linearNoise_detail]
  exact (hω t).1.symm

/-- The genuine localized integrals of the actual F2 factor against the
actual innovation difference stabilize at the working horizon. The loss
keeps the changing native gain and needs only its proved integrability. -/
theorem nativeDetailFactor_terminal (d b c : Fin N) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ᶠ k : ℕ in atTop,
      itoVecCont E.ground.brownian E.horizon
        (E.nativeWeightedRow (detailFunctional d b c) d c (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) E.horizon ω =
      integratedLossFactor (Retelling.detailLoss (E.supportHistory ω) d c) E.horizon *
        Retelling.detailNoise (E.supportHistory ω) d b c E.horizon -
        ∫ s in (0 : ℝ)..(E.horizon : ℝ),
          Retelling.detailNoise (E.supportHistory ω) d b c s *
            (Retelling.detailLoss (E.supportHistory ω) d c s *
              integratedLossFactor (Retelling.detailLoss (E.supportHistory ω) d c) s) := by
  have := E.ground.probability
  filter_upwards [E.nativeWeightedRow_remove (detailFunctional d b c) d c,
    E.nativeDetailNoise_integral_rep d b c] with ω hr hn
  filter_upwards [hr] with k hk
  have hH : E.linearNoise (detailFunctional d b c) E.horizon ω =
      Retelling.detailNoise (E.supportHistory ω) d b c E.horizon := by
    simpa only [Real.toNNReal_coe] using hn E.horizon
  rw [hH] at hk
  simp_rw [hn] at hk
  exact hk

end
end MindFormal.StateExperiment
