import MindTag
import MindFormal.Run.A648CenteredOccupation.FirstMoments
import MindFormal.Run.A617Market.WriterRows

set_option linter.style.header false

namespace MindFormal.A648CenteredOccupation
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration A617Market
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 18.11.6; ORDER L649. P: a complete native encounter, actual finite random
duration and any activity coordinate, with the original finite-source noise.
H: the printed invariant endpoint laws and first moments in StationaryCoordinate,
positive mean duration, target/activity occupation integrability, no upper wall,
and PM1 §2's FirstMomentUnstopping expectation passage for this actual coordinate.
Supplied proof steps: none. C: nu times full-target minus activity occupation plus
the actual physical floor-push rate is zero, and that rate is nonnegative. The
full pool, current causal input, unfinished pulse and every moving writer remain
inside the target. Actual innovation centering is derived from the checked stopped
original rows before taking their expectations' limit; no second-moment hold is
added. An invariant distribution is a printed hold, not a constructed conclusion. -/
@[clause "18.11" 6]
theorem result_18_11_6_L649 (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a))
    (hτ : 0 < durationMean (μ := μ) τ)
    (h : StationaryCoordinate E τ a (.inr (.inl i)))
    (passage : FirstMomentUnstopping E τ a (.inr (.inl i)))
    (hu : (E.normal.range a).upper (.inr (.inl i)) = none)
    (hT : OccupationIntegrable (μ := μ) τ (activityTarget E a i))
    (hx : OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ mindActivity (E.observed.path a t ω) i)) :
    (E.observed.member a).drift.activity.ν *
      (occupation (μ := μ) τ (activityTarget E a i) -
        occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i)) +
      pushRate E τ a (.inr (.inl i)) = 0 ∧
      0 ≤ pushRate E τ a (.inr (.inl i)) := by
  have hb := activity_occupation E τ a i h hT hx
  rw [innovationRate_zero E τ a _ passage, add_zero] at hb
  exact ⟨hb, pushRate_nonnegative E τ hτ a _ hu⟩

/-- 18.11.8; ORDER L649. P: every full relation coordinate of the same native
encounter and actual duration. H: invariant endpoint law and first moments,
PM1's stopped-expectation passage for this original coordinate, the printed
forcing/product occupation moments, and native signed W's absent boundaries.
Supplied proof steps: none. C: complete forcing occupation equals full matrix
times row occupation. Both II writers, gain evaluated on every actual residual,
all value kinds/horizons, native pulses and causal input feedback are retained.
Actual stopped row means are proved zero before the limit; neither global
square integrability, independent rows nor constant gain is assumed. -/
@[clause "18.11" 8]
theorem result_18_11_8_L649 (τ : Ω → ℝ≥0) (a : A) (i j : Fin (N a))
    (h : StationaryCoordinate E τ a (.inl (i, j)))
    (passage : FirstMomentUnstopping E τ a (.inl (i, j)))
    (hl : (E.normal.range a).lower (.inl (i, j)) = none)
    (hu : (E.normal.range a).upper (.inl (i, j)) = none)
    (hF : OccupationIntegrable (μ := μ) τ (rowForce E a i j))
    (hP : OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω *
        mindRelation (E.observed.path a t ω) i k)) :
    occupation (μ := μ) τ (rowForce E a i j) =
      occupation (μ := μ) τ (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω *
        mindRelation (E.observed.path a t ω) i k) := by
  have hb := relation_occupation E τ a i j h hl hu hF hP
  simpa only [innovationRate_zero E τ a _ passage, add_zero] using hb

/-- 18.11.9; ORDER L649. P/H: the same full actual relation row, invariant
first moments and original stopped-expectation passage, with each printed matrix
entry/product occupation moment and native absent signed-W boundaries.
Supplied proof steps: none. C: forcing occupation equals the mean matrix times
the mean row plus every entrywise matrix/row covariance, in the exact algebraic
PM1.2 form. The gain remains inside each matrix entry and product; no independence,
diagonal closure, frozen gain or second-moment stopping premise is added. The
actual original innovation mean is derived zero internally, rather than retained
as a remainder or supplied as a centering hypothesis. -/
@[clause "18.11" 9]
theorem result_18_11_9_L649 (τ : Ω → ℝ≥0) (a : A) (i j : Fin (N a))
    (h : StationaryCoordinate E τ a (.inl (i, j)))
    (passage : FirstMomentUnstopping E τ a (.inl (i, j)))
    (hl : (E.normal.range a).lower (.inl (i, j)) = none)
    (hu : (E.normal.range a).upper (.inl (i, j)) = none)
    (hF : OccupationIntegrable (μ := μ) τ (rowForce E a i j))
    (hP : OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω *
        mindRelation (E.observed.path a t ω) i k))
    (hH : ∀ k, OccupationIntegrable (μ := μ) τ (rowMatrix E a i j k))
    (hHW : ∀ k, OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ rowMatrix E a i j k t ω *
        mindRelation (E.observed.path a t ω) i k)) :
    occupation (μ := μ) τ (rowForce E a i j) =
      (∑ k, occupation (μ := μ) τ (rowMatrix E a i j k) *
        occupation (μ := μ) τ (fun t ω ↦ mindRelation (E.observed.path a t ω) i k)) +
      ∑ k, occupation (μ := μ) τ (fun t ω ↦ rowMatrix E a i j k t ω *
        (mindRelation (E.observed.path a t ω) i k -
          occupation (μ := μ) τ (fun u ξ ↦ mindRelation (E.observed.path a u ξ) i k))) := by
  have hb := relation_covariance E τ a i j h hl hu hF hP hH hHW
  simpa only [innovationRate_zero E τ a _ passage, add_zero] using hb

/-- 18.11.10; ORDER L649. P: each actual content, value kind and horizon of the
complete native encounter with its own learning rate and nonlinear III response.
H: invariant coordinate endpoint law, the printed first moments, this coordinate's
original stopped-expectation passage, and absent physical boundaries for signed v.
Supplied proof steps: none. C: occupation of the entire C_i eta_k response of the
full assembled residual is zero. All kinds/horizons, D4 presence motion, actual
inputs and unequal rates remain. Checked original stopped means and the printed
limit derive actual centering; no actual second moment or square unstopping hold
is imposed on this first-moment conclusion. -/
@[clause "18.11" 10]
theorem result_18_11_10_L649 (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a))
    (v : V a) (k : Fin (n a))
    (h : StationaryCoordinate E τ a (.inr (.inr (.inl (i, k, v)))))
    (passage : FirstMomentUnstopping E τ a (.inr (.inr (.inl (i, k, v)))))
    (hl : (E.normal.range a).lower (.inr (.inr (.inl (i, k, v)))) = none)
    (hu : (E.normal.range a).upper (.inr (.inr (.inl (i, k, v)))) = none) :
    occupation (μ := μ) τ (fun t ω ↦
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i) *
      (E.observed.member a).drift.η k *
      (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
          (E.observed.path a t ω) v) k) = 0 := by
  have hb := value_occupation E τ a i v k h hl hu
  simpa only [innovationRate_zero E τ a _ passage, add_zero] using hb

end
end MindFormal.A648CenteredOccupation
