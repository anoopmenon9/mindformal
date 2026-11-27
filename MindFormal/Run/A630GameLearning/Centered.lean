import MindFormal.Run.A652JudgmentBalance.Stationary
import Mathlib.Probability.Martingale.Basic

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld NativeExpectationRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The printed true-martingale hold on [0,T], expressed by constant
extension after T. This is the original innovation of the complete native
coordinate equation. It is neither a desired balance nor a zero-mean premise. -/
def TrueNoise (a : A) (T : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : Prop :=
  Martingale (fun s ↦ innovation E a (min s T) c) ℱ μ

theorem noise_initial (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    innovation E a 0 c =ᵐ[μ] 0 := by
  filter_upwards [E.normal.zero, E.normal.net] with ω hz hn
  simp [innovation, accumulated, hn a 0, (hz a).1, (hz a).2]

/-- Martingale conditional expectations, not stationarity or localization,
center the actual original stochastic term at the averaging horizon. -/
theorem noise_mean (a : A) (T : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hm : TrueNoise E a T c) : (∫ ω, innovation E a T c ω ∂μ) = 0 := by
  have hh := hm.setIntegral_eq (i := 0) (j := T) bot_le MeasurableSet.univ
  simp only [Measure.restrict_univ, min_self, min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le)] at hh
  rw [← hh]
  exact (integral_congr_ae (noise_initial E a c)).trans (integral_zero _ _)

theorem centered (a : A) (T : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (H : A617Judgment.StationaryMoments E a T c) (hm : TrueNoise E a T c) :
    (∫ ω, drift E a ω 0 c ∂μ) + (∫ ω, E.observed.push a T ω c ∂μ) / T = 0 := by
  simpa only [noise_mean E a T c hm, add_zero] using
    (A617Judgment.stationary_balance E a T c H).2

theorem relation_centered (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (T : ℝ≥0) (i j : Fin (N a))
    (H : A617Judgment.StationaryMoments E a T (.inl (i, j)))
    (hm : TrueNoise E a T (.inl (i, j))) :
    (∫ ω, A652JudgmentBalance.relationWriter E a i j 0 ω ∂μ) = 0 := by
  have hb := centered E a T _ H hm
  have hp := A617Market.push_absent E a (.inl (i, j))
    (boundary.relation_lower a i j) (boundary.relation_upper a i j)
  have hz : (∫ ω, E.observed.push a T ω (.inl (i, j)) ∂μ) = 0 :=
    (integral_congr_ae (hp.mono fun ω hω ↦ hω T)).trans (integral_zero _ _)
  simpa only [A652JudgmentBalance.relationWriter_eq, hz, zero_div, add_zero] using hb

theorem value_centered (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (T : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (H : A617Judgment.StationaryMoments E a T (.inr (.inr (.inl (i, k, v)))))
    (hm : TrueNoise E a T (.inr (.inr (.inl (i, k, v))))) :
    (∫ ω, (E.observed.member a).drift.presence (mindTrace (E.observed.path a 0 ω) i) *
      (E.observed.member a).drift.η k * (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
          (E.observed.path a 0 ω) v) k ∂μ) = 0 := by
  have hb := centered E a T _ H hm
  have hp := A617Market.push_absent E a (.inr (.inr (.inl (i, k, v))))
    (boundary.value_lower a i k v) (boundary.value_upper a i k v)
  have hz : (∫ ω, E.observed.push a T ω (.inr (.inr (.inl (i, k, v)))) ∂μ) = 0 :=
    (integral_congr_ae (hp.mono fun ω hω ↦ hω T)).trans (integral_zero _ _)
  rw [hz, zero_div, add_zero] at hb
  exact hb

theorem activity_centered (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (T : ℝ≥0) (i : Fin (N a))
    (H : A617Judgment.StationaryMoments E a T (.inr (.inl i)))
    (hm : TrueNoise E a T (.inr (.inl i))) :
    (E.observed.member a).drift.activity.ν *
      ((∫ ω, mindActivity (E.observed.path a 0 ω) i ∂μ) -
       (∫ ω, A617Market.activityTarget E a i 0 ω ∂μ)) =
         A652JudgmentBalance.reflectionRate E a T i ∧
      0 ≤ A652JudgmentBalance.reflectionRate E a T i := by
  have hb := centered E a T _ H hm
  change (∫ ω, (E.observed.member a).drift.activity.ν *
    (A617Market.activityTarget E a i 0 ω - mindActivity (E.observed.path a 0 ω) i) ∂μ) + _ = 0 at hb
  have hx : Integrable (fun ω ↦ mindActivity (E.observed.path a 0 ω) i) μ := H.initial
  rw [integral_const_mul, integral_sub
    (A652JudgmentBalance.activity_target_integrable E a T i H) hx,
    ← A652JudgmentBalance.reflectionRate_eq_push E boundary a T i] at hb
  exact ⟨by linarith, A652JudgmentBalance.reflectionRate_nonnegative E a T i⟩

end
end MindFormal.A630GameLearning.Sequential
