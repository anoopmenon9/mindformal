import MindFormal.Run.A652JudgmentBalance.FirstMoments
import MindFormal.Run.A617Market.WriterRows
import MindFormal.Run.A648CenteredOccupation.CoordinateHolds

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A652JudgmentBalance
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld NativeExpectationRepair
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Only the coordinates with original stochastic loading need an unstopping
hold. D4 centering will follow from its admitted zero loading. -/
structure NoisyPassages (a : A) (t : ℝ≥0) : Prop where
  relation : ∀ i j, FirstMomentPassage E a t (.inl (i, j))
  activity : ∀ i, FirstMomentPassage E a t (.inr (.inl i))
  value : ∀ i k v, FirstMomentPassage E a t (.inr (.inr (.inl (i, k, v))))

omit [Fintype J] in
/-- Joint writer integrability and its stationary laws supply the writer's
initial L1 moment; no separate target or product centering is assumed. -/
theorem initial_drift_integrable (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (H : A617Judgment.StationaryMoments E a t c) :
    Integrable (fun ω ↦ drift E a ω 0 c) μ := by
  have ht : volume (Ioc (0 : ℝ) (t : ℝ)) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr (show (0 : ℝ) < t from H.positive)).ne'
  obtain ⟨s, hs, hi⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ht H.jointDrift.prod_left_ae
  exact (H.stationaryDrift s hs).integrable_iff.mp hi

theorem centered_coordinate (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (H : A617Judgment.StationaryMoments E a t c)
    (passage : FirstMomentPassage E a t c) :
    (∫ ω, drift E a ω 0 c ∂μ) + (∫ ω, E.observed.push a t ω c ∂μ) / t = 0 := by
  have hb := (A617Judgment.stationary_balance E a t c H).2
  simpa only [innovation_mean_zero E a t c H passage, add_zero] using hb

omit [Fintype J] in
theorem activity_push_lower (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (i : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ s, E.observed.push a s ω (.inr (.inl i)) =
      E.normal.lower a s ω (.inr (.inl i)) := by
  filter_upwards [E.normal.net, E.normal.upper_absent] with ω hn hu s
  rw [hn a s]
  simp only [Pi.sub_apply, hu a _ (boundary.activity_upper a i) s, sub_zero]

omit [Fintype J] in
/-- The physical activity regulator is supported at zero, never at a
localization wall. This is a consequence of the actual normal-push contract. -/
theorem activity_reflection_support (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (i : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ s u, s ≤ u →
      (∀ v ∈ Icc s u, 0 < mindActivity (E.observed.path a v ω) i) →
      E.normal.lower a s ω (.inr (.inl i)) = E.normal.lower a u ω (.inr (.inl i)) := by
  filter_upwards [E.normal.lower_support] with ω hs s u hsu hx
  exact hs a _ 0 (boundary.activity_lower a i) s u hsu hx

def reflectionRate (a : A) (t : ℝ≥0) (i : Fin (N a)) : ℝ :=
  (∫ ω, E.normal.lower a t ω (.inr (.inl i)) ∂μ) / t

omit [Fintype J] in
theorem reflectionRate_eq_push (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a)) :
    reflectionRate E a t i = (∫ ω, E.observed.push a t ω (.inr (.inl i)) ∂μ) / t := by
  unfold reflectionRate
  rw [integral_congr_ae ((activity_push_lower E boundary a i).mono fun ω hω ↦ (hω t).symm)]

omit [Fintype J] in
theorem reflectionRate_nonnegative (a : A) (t : ℝ≥0) (i : Fin (N a)) :
    0 ≤ reflectionRate E a t i := by
  apply div_nonneg _ t.coe_nonneg
  apply integral_nonneg_of_ae
  filter_upwards [E.normal.lower_monotone, E.normal.zero] with ω hm hz
  have h := hm a (.inr (.inl i)) (show 0 ≤ t from bot_le)
  simpa only [(hz a).1, Pi.zero_apply] using h

omit [Fintype J] in
theorem activity_target_integrable (a : A) (t : ℝ≥0) (i : Fin (N a))
    (H : A617Judgment.StationaryMoments E a t (.inr (.inl i))) :
    Integrable (fun ω ↦ A617Market.activityTarget E a i 0 ω) μ := by
  have hd := initial_drift_integrable E a t _ H
  have hν := (E.observed.member a).drift.activity.ν_pos.ne'
  have hh : Integrable (fun ω ↦ A617Market.activityTarget E a i 0 ω -
      mindActivity (E.observed.path a 0 ω) i) μ :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hν) _).mp hd
  have hx : Integrable (fun ω ↦ mindActivity (E.observed.path a 0 ω) i) μ := H.initial
  apply (hh.add hx).congr
  exact .of_forall fun ω ↦ sub_add_cancel _ _

theorem activity_balance (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a))
    (H : A617Judgment.StationaryMoments E a t (.inr (.inl i)))
    (passage : FirstMomentPassage E a t (.inr (.inl i))) :
    (E.observed.member a).drift.activity.ν *
      ((∫ ω, A617Market.activityTarget E a i 0 ω ∂μ) -
        (∫ ω, mindActivity (E.observed.path a 0 ω) i ∂μ)) + reflectionRate E a t i = 0 := by
  have hb := centered_coordinate E a t _ H passage
  have hx : Integrable (fun ω ↦ mindActivity (E.observed.path a 0 ω) i) μ := H.initial
  change (∫ ω, (E.observed.member a).drift.activity.ν *
    (A617Market.activityTarget E a i 0 ω - mindActivity (E.observed.path a 0 ω) i) ∂μ) + _ = 0 at hb
  rw [integral_const_mul, integral_sub (activity_target_integrable E a t i H) hx,
    ← reflectionRate_eq_push E boundary a t i] at hb
  exact hb

omit [Fintype J] in
/-- J7's complete matrix row, entrywise, with the moving gain inside
the expectation and both correlated writers retained. -/
def relationWriter (a : A) (i j : Fin (N a)) (s : ℝ≥0) (ω : Ω) : ℝ :=
  let d := (E.observed.member a).drift
  let x := E.observed.path a s ω
  A617Market.receivedGain E a s ω *
    (d.presence (mindTrace x j) *
      ((1 - d.β) * d.drive (E.observed.input s ω a i) (E.observed.rawMode s ω a i)
        (mindValue x i) + d.β * mindActivity x i) -
      ((1 - d.β) * d.presence (mindTrace x j) *
        (∑ k, mindRelation x i k * mindActivity x k) +
        d.β * mindActivity x i * mindRelation x i j))

omit [Fintype J] in
theorem relationWriter_eq (a : A) (i j : Fin (N a)) (s : ℝ≥0) (ω : Ω) :
    relationWriter E a i j s ω = drift E a ω s (.inl (i, j)) := by
  dsimp [relationWriter, A617Market.receivedGain, drift, member, input, mode, state,
    assembledDrift]
  ring

theorem relation_balance (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i j : Fin (N a))
    (H : A617Judgment.StationaryMoments E a t (.inl (i, j)))
    (passage : FirstMomentPassage E a t (.inl (i, j))) :
    (∫ ω, relationWriter E a i j 0 ω ∂μ) = 0 := by
  have hb := centered_coordinate E a t _ H passage
  have hp := A617Market.push_absent E a (.inl (i, j))
    (boundary.relation_lower a i j) (boundary.relation_upper a i j)
  have hz : (∫ ω, E.observed.push a t ω (.inl (i, j)) ∂μ) = 0 :=
    (integral_congr_ae (hp.mono fun ω hω ↦ hω t)).trans (integral_zero _ _)
  simpa only [relationWriter_eq, hz, zero_div, add_zero] using hb

theorem value_balance (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (H : A617Judgment.StationaryMoments E a t (.inr (.inr (.inl (i, k, v)))))
    (passage : FirstMomentPassage E a t (.inr (.inr (.inl (i, k, v))))) :
    (∫ ω, (E.observed.member a).drift.presence (mindTrace (E.observed.path a 0 ω) i) *
      (E.observed.member a).drift.η k * (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
          (E.observed.path a 0 ω) v) k ∂μ) = 0 := by
  have hb := centered_coordinate E a t _ H passage
  have hp := A617Market.push_absent E a (.inr (.inr (.inl (i, k, v))))
    (boundary.value_lower a i k v) (boundary.value_upper a i k v)
  have hz : (∫ ω, E.observed.push a t ω (.inr (.inr (.inl (i, k, v)))) ∂μ) = 0 :=
    (integral_congr_ae (hp.mono fun ω hω ↦ hω t)).trans (integral_zero _ _)
  rw [hz, zero_div, add_zero] at hb
  exact hb

omit [Fintype J] in
theorem trace_balance [Countable J] (a : A) (t : ℝ≥0) (i : Fin (N a)) (l : Λ a)
    (Hx : A617Judgment.StationaryMoments E a t (.inr (.inl i)))
    (Hr : A617Judgment.StationaryMoments E a t (.inr (.inr (.inr (i, l))))) :
    (∫ ω, mindTrace (E.observed.path a 0 ω) i l ∂μ) =
      ∫ ω, mindActivity (E.observed.path a 0 ω) i ∂μ := by
  have hb := (A617Judgment.stationary_balance E a t _ Hr).2
  have hi : (∫ ω, NativeExpectationRepair.innovation E a t
      (.inr (.inr (.inr (i, l)))) ω ∂μ) = 0 := by
    simp_rw [native_innovation_eq]
    exact (integral_congr_ae ((A617Market.trace_innovation_zero E a i l).mono
      fun ω hω ↦ hω t)).trans (integral_zero _ _)
  have hp : (∫ ω, E.observed.push a t ω (.inr (.inr (.inr (i, l)))) ∂μ) = 0 :=
    (integral_congr_ae (E.normal.trace_zero.mono fun ω hω ↦ hω a t i l)).trans
      (integral_zero _ _)
  rw [hi, hp, add_zero, zero_div, add_zero] at hb
  change (∫ ω, (E.observed.member a).rate l *
    (mindActivity (E.observed.path a 0 ω) i - mindTrace (E.observed.path a 0 ω) i l) ∂μ) = 0 at hb
  have hx : Integrable (fun ω ↦ mindActivity (E.observed.path a 0 ω) i) μ := Hx.initial
  have hr : Integrable (fun ω ↦ mindTrace (E.observed.path a 0 ω) i l) μ := Hr.initial
  rw [integral_const_mul, integral_sub hx hr] at hb
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left
    ((E.admitted a).rate_positive l).ne')).symm

end
end MindFormal.A652JudgmentBalance
