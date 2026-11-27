import MindFormal.Chapters.Ch17.A640Standards.MovingWorld
import MindFormal.Run.GivenHistoryDynamics.Trace
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The history reweighting is D4 on the actual moving continuation.
The activity integrand changes when the rest of the mind responds. -/
@[clause "19.22" 59 62]
theorem result_history_19_22_59_62_L641 :
    ∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (l : Λ a) (t : ℝ≥0),
    mindTrace (E.observed.path a t ω) i l =
      Real.exp (-(E.observed.member a).rate l * t) *
        mindTrace (E.observed.path a 0 ω) i l +
      (E.observed.member a).rate l * (∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-(E.observed.member a).rate l * ((t : ℝ)-s)) *
          mindActivity (state E.observed a ω s) i) :=
  GivenHistoryDynamics.trace_convolution E

/-- At a matched instantaneous state the trace-rate direction is the
signed difference x-r. Both signs occur in physical states, so neither
rate nor read time carries an unconditional episode ordering. -/
@[clause "19.22" 59 62]
theorem result_signed_history_19_22_59_62_L641 {rate₁ rate₂ x r : ℝ} (hrate : rate₁ < rate₂) :
    (rate₂*(x-r)-rate₁*(x-r) = (rate₂-rate₁)*(x-r)) ∧
    (0 < rate₂*(x-r)-rate₁*(x-r) ↔ r < x) ∧
    (rate₂*(x-r)-rate₁*(x-r) < 0 ↔ x < r) ∧
    (0 < rate₂*(1-0)-rate₁*(1-0)) ∧
    (rate₂*(0-1)-rate₁*(0-1) < 0) := by
  have he : rate₂*(x-r)-rate₁*(x-r) = (rate₂-rate₁)*(x-r) := by ring
  refine ⟨he,?_,?_,by linarith,by linarith⟩
  · rw [he,mul_pos_iff_of_pos_left (sub_pos.mpr hrate),sub_pos]
  · rw [he]
    constructor
    · intro h
      by_contra hn
      have := mul_nonneg (sub_pos.mpr hrate).le (sub_nonneg.mpr (le_of_not_gt hn))
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hrate) (sub_neg.mpr h)

/-- Orthogonal full-II modes retain their initial contrast and the
original projected innovation. Gain and both writers remain in the
retention dose; no expectation of an endogenous innovation is discarded. -/
@[clause "19.62" 3]
theorem result_orthogonal_19_62_3_L641
    (a : A) (i : Fin (N a)) (b : Fin (N a) → ℝ)
    (lower : ∀ j, (E.normal.range a).lower (.inl (i, j)) = none)
    (upper : ∀ j, (E.normal.range a).upper (.inl (i, j)) = none) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ H : ℝ≥0,
    H ≤ (E.equations.window k).time ω →
    (∀ t ∈ Icc (0 : ℝ) H,
      (∑ j,b j*(E.observed.member a).drift.presence
        (mindTrace (state E.observed a ω t) j)) = 0) →
    row E a ω i b H = doseRetention (loss E a ω i) H * row E a ω i b 0 +
      byParts E a ω i (projectedNoise E k a ω i b) H := by
  filter_upwards [projection_history E,E.normal.net,E.normal.lower_absent,
    E.normal.upper_absent] with ω hh hn hl hu k H hH horth
  have hpush : projectedPush E a ω i b = 0 := by
    funext t
    unfold projectedPush
    apply Finset.sum_eq_zero
    intro j _
    rw [hn a t.toNNReal]
    simp only [Pi.sub_apply,hl a _ (lower j),hu a _ (upper j),sub_self,mul_zero]
  have hforce : forcingDose E a ω i b H = 0 := by
    unfold forcingDose
    calc
      _ = ∫ s in (0 : ℝ)..(H : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc (0 : ℝ) H := by
          rw [uIcc_of_le H.coe_nonneg] at ht
          exact ht
        simp only [forcing,horth t ht',mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  have he := hh k a H hH i b
  rw [hforce,hpush] at he
  simpa only [byParts,Pi.zero_apply,mul_zero,intervalIntegral.integral_zero,
    sub_self,add_zero] using he

end
end MindFormal.A640Standards
