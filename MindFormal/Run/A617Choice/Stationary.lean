import MindFormal.Run.A652JudgmentBalance.Stationary

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld NativeExpectationRepair
open A652JudgmentBalance
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The true-martingale hold printed in PT1 applies to the actual original
innovation, identified on the original windows by innovation_original.
It is not inferred from stationary moments or localization. -/
def OriginalMartingale (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : Prop :=
  Martingale (fun t ω ↦ innovation E a t c ω) ℱ μ

theorem innovation_zero (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    innovation E a 0 c =ᵐ[μ] 0 := by
  filter_upwards [innovation_original E a] with ω hω
  obtain ⟨k, _, _, hk⟩ := hω 0
  simpa only [Pi.zero_apply, rowCont_zero] using hk c

/-- A true martingale's expectation is its initial expectation. The initial
value is zero by the actual original stochastic-integral identity. -/
theorem original_mean_zero (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (h : OriginalMartingale E a c) :
    (∫ ω, innovation E a t c ω ∂μ) = 0 := by
  have he := h.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le)
    (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at he
  rw [ ← he, integral_congr_ae (innovation_zero E a c)]
  exact integral_zero _ _

theorem centered_coordinate (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (H : A617Judgment.StationaryMoments E a t c)
    (h : OriginalMartingale E a c) :
    (∫ ω, drift E a ω 0 c ∂μ) +
      (∫ ω, E.observed.push a t ω c ∂μ) / t = 0 := by
  simpa only [original_mean_zero E a t c h, add_zero] using
    (A617Judgment.stationary_balance E a t c H).2

theorem relation_balance (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i j : Fin (N a))
    (H : A617Judgment.StationaryMoments E a t (.inl (i, j)))
    (h : OriginalMartingale E a (.inl (i, j))) :
    (∫ ω, relationWriter E a i j 0 ω ∂μ) = 0 := by
  have hb := centered_coordinate E a t _ H h
  have hp := A617Market.push_absent E a (.inl (i, j))
    (boundary.relation_lower a i j) (boundary.relation_upper a i j)
  have hz : (∫ ω, E.observed.push a t ω (.inl (i, j)) ∂μ) = 0 :=
    (integral_congr_ae (hp.mono fun ω hω ↦ hω t)).trans (integral_zero _ _)
  simpa only [relationWriter_eq, hz, zero_div, add_zero] using hb

theorem value_balance (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (H : A617Judgment.StationaryMoments E a t (.inr (.inr (.inl (i, k, v)))))
    (h : OriginalMartingale E a (.inr (.inr (.inl (i, k, v))))) :
    (∫ ω, (E.observed.member a).drift.presence (mindTrace (E.observed.path a 0 ω) i) *
      (E.observed.member a).drift.η k * (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
          (E.observed.path a 0 ω) v) k ∂μ) = 0 := by
  have hb := centered_coordinate E a t _ H h
  have hp := A617Market.push_absent E a (.inr (.inr (.inl (i, k, v))))
    (boundary.value_lower a i k v) (boundary.value_upper a i k v)
  have hz : (∫ ω, E.observed.push a t ω (.inr (.inr (.inl (i, k, v)))) ∂μ) = 0 :=
    (integral_congr_ae (hp.mono fun ω hω ↦ hω t)).trans (integral_zero _ _)
  rw [hz, zero_div, add_zero] at hb
  exact hb

theorem activity_balance (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a))
    (H : A617Judgment.StationaryMoments E a t (.inr (.inl i)))
    (h : OriginalMartingale E a (.inr (.inl i))) :
    (E.observed.member a).drift.activity.ν *
      ((∫ ω, A617Market.activityTarget E a i 0 ω ∂μ) -
        (∫ ω, mindActivity (E.observed.path a 0 ω) i ∂μ)) + reflectionRate E a t i = 0 := by
  have hb := centered_coordinate E a t _ H h
  have hx : Integrable (fun ω ↦ mindActivity (E.observed.path a 0 ω) i) μ := H.initial
  change (∫ ω, (E.observed.member a).drift.activity.ν *
    (A617Market.activityTarget E a i 0 ω - mindActivity (E.observed.path a 0 ω) i) ∂μ) + _ = 0 at hb
  rw [integral_const_mul, integral_sub (activity_target_integrable E a t i H) hx,
    ← reflectionRate_eq_push E boundary a t i] at hb
  exact hb

end
end MindFormal.A617Choice
