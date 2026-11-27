import MindFormal.Run.A617Choice.Encounter

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Stationary centering at the one tested horizon. The mean-zero premise
is on the actual original innovation identified by innovation_original;
its integrability follows from the native stationary moment holds. -/
namespace MindFormal.A683ExperienceMean
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld NativeExpectationRepair
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Only the innovation expectation at t is supplied. Neither a martingale
process, an unstopping passage nor a loading-square bound is assumed. -/
theorem centered_coordinate (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (H : A617Judgment.StationaryMoments E a t c)
    (hz : (∫ ω, innovation E a t c ω ∂μ) = 0) :
    Integrable (innovation E a t c) μ ∧
      (∫ ω, drift E a ω 0 c ∂μ) +
        (∫ ω, E.observed.push a t ω c ∂μ) / t = 0 := by
  obtain ⟨hi, hb⟩ := A617Judgment.stationary_balance E a t c H
  exact ⟨hi, by simpa only [hz, add_zero] using hb⟩

/-- Both complete II writers and their moving gain remain inside the
joint expectation; the absent relation regulator is derived natively. -/
theorem relation_balance (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i j : Fin (N a))
    (H : A617Judgment.StationaryMoments E a t (.inl (i, j)))
    (hz : (∫ ω, innovation E a t (.inl (i, j)) ω ∂μ) = 0) :
    (∫ ω, A652JudgmentBalance.relationWriter E a i j 0 ω ∂μ) = 0 := by
  have hb := (centered_coordinate E a t _ H hz).2
  have hp := A617Market.push_absent E a (.inl (i, j))
    (boundary.relation_lower a i j) (boundary.relation_upper a i j)
  have hpush : (∫ ω, E.observed.push a t ω (.inl (i, j)) ∂μ) = 0 :=
    (integral_congr_ae (hp.mono fun ω hω ↦ hω t)).trans (integral_zero _ _)
  simpa only [A652JudgmentBalance.relationWriter_eq, hpush, zero_div, add_zero] using hb

/-- Each III kind/rate/horizon is centered separately. The physical native
boundaries, not a new writer-balance premise, remove its value regulator. -/
theorem value_balance (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (H : A617Judgment.StationaryMoments E a t (.inr (.inr (.inl (i, k, v)))))
    (hz : (∫ ω, innovation E a t (.inr (.inr (.inl (i, k, v)))) ω ∂μ) = 0) :
    (∫ ω, (E.observed.member a).drift.presence (mindTrace (E.observed.path a 0 ω) i) *
      (E.observed.member a).drift.η k * (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
          (E.observed.path a 0 ω) v) k ∂μ) = 0 := by
  have hb := (centered_coordinate E a t _ H hz).2
  have hp := A617Market.push_absent E a (.inr (.inr (.inl (i, k, v))))
    (boundary.value_lower a i k v) (boundary.value_upper a i k v)
  have hpush : (∫ ω, E.observed.push a t ω (.inr (.inr (.inl (i, k, v)))) ∂μ) = 0 :=
    (integral_congr_ae (hp.mono fun ω hω ↦ hω t)).trans (integral_zero _ _)
  rw [hpush, zero_div, add_zero] at hb
  exact hb

end
end MindFormal.A683ExperienceMean
