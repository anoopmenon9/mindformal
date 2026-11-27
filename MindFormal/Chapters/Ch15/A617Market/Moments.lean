import MindTag
import MindFormal.Run.A617Market.WriterRows

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Market
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Countable J] in
/-- 18.11.6, L618 corrected actual-innovation form. P: a complete native
encounter, its possibly random finite unbounded duration, and any member/activity
coordinate. H: the actual incoming/outgoing coordinate laws agree; the displayed
state, complete drift, regulator, original innovation and occupation integrals
are integrable; expected duration is positive; there is no upper physical wall.
C: full normalized-target minus activity occupation, times nu, plus the actual
floor-push rate and actual innovation mean rate is zero, and the floor-push rate
is nonnegative. The target uses the full pool, current causal input, native
pulse, all relations and all value kinds. A zero innovation mean is not inferred
from stationarity or localization (A611); it may be removed only with its own
true-martingale/unstopping justification. No invariant measure is constructed. -/
@[clause "18.11" 6]
theorem result_18_11_6_L618 (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a))
    (hτ : 0 < durationMean (μ := μ) τ)
    (h : StationaryCoordinate E τ a (.inr (.inl i)))
    (hu : (E.normal.range a).upper (.inr (.inl i))=none)
    (hT : OccupationIntegrable (μ := μ) τ (activityTarget E a i))
    (hx : OccupationIntegrable (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i)) :
    (E.observed.member a).drift.activity.ν*
      (occupation (μ := μ) τ (activityTarget E a i)-
        occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i))+
      pushRate E τ a (.inr (.inl i))+innovationRate E τ a (.inr (.inl i))=0 ∧
      0 ≤ pushRate E τ a (.inr (.inl i)) :=
  ⟨activity_occupation E τ a i h hT hx,pushRate_nonnegative E τ hτ a _ hu⟩

/-- 18.11.7, L618. P: any member, content and D4 horizon of the complete native
encounter. H: equal actual endpoint/start trace laws and the actual L1 occupation
and increment holds in StationaryCoordinate. C: trace and activity occupation
means agree. The original trace innovation is proved zero from admission's
zero trace loading on countably covering original-noise windows; D4 has no
physical push. This does not impose zero means on other original innovations. -/
@[clause "18.11" 7]
theorem result_18_11_7_L618 (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a)) (l : Λ a)
    (h : StationaryCoordinate E τ a (.inr (.inr (.inr (i,l)))))
    (hx : OccupationIntegrable (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hr : OccupationIntegrable (μ := μ) τ (fun t ω ↦ mindTrace (E.observed.path a t ω) i l)) :
    occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i)=
      occupation (μ := μ) τ (fun t ω ↦ mindTrace (E.observed.path a t ω) i l) :=
  trace_occupation E τ a i l h hx hr

omit [Countable J] in
/-- 18.11.8, L618 corrected actual-innovation form. P: every full relation row
of a complete native encounter. H: equal actual endpoint/start coordinate laws,
its stated L1 moments/occupations, and no physical relation boundary. C: the mean
complete forcing plus the actual original innovation rate equals the mean full
matrix-product load. Both force and matrix keep M of every residual, every
kind/horizon, both beta terms, the self term and all input/pulse feedback. No
independence, constant gain, supplied mean-writer equality, or zero-mean
local-martingale inference is used. -/
@[clause "18.11" 8]
theorem result_18_11_8_L618 (τ : Ω → ℝ≥0) (a : A) (i j : Fin (N a))
    (h : StationaryCoordinate E τ a (.inl (i,j)))
    (hl : (E.normal.range a).lower (.inl (i,j))=none)
    (hu : (E.normal.range a).upper (.inl (i,j))=none)
    (hF : OccupationIntegrable (μ := μ) τ (rowForce E a i j))
    (hP : OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k)) :
    occupation (μ := μ) τ (rowForce E a i j)+innovationRate E τ a (.inl (i,j))=
      occupation (μ := μ) τ
        (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k) :=
  relation_occupation E τ a i j h hl hu hF hP

omit [Countable J] in
/-- 18.11.9, L618 corrected actual-innovation form. P/H: the same complete
relation row, with entrywise matrix and matrix/row-product occupation L1 holds.
C: the full matrix mean times the row mean retains the sum of every matrix/row
covariance correction; forcing retains the actual original innovation rate.
The gain is inside every entry and product, with no diagonal or independent-row
closure. These are actual occupation means, not a reference mean substitution. -/
@[clause "18.11" 9]
theorem result_18_11_9_L618 (τ : Ω → ℝ≥0) (a : A) (i j : Fin (N a))
    (h : StationaryCoordinate E τ a (.inl (i,j)))
    (hl : (E.normal.range a).lower (.inl (i,j))=none)
    (hu : (E.normal.range a).upper (.inl (i,j))=none)
    (hF : OccupationIntegrable (μ := μ) τ (rowForce E a i j))
    (hP : OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k))
    (hH : ∀ k, OccupationIntegrable (μ := μ) τ (rowMatrix E a i j k))
    (hHW : ∀ k, OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k)) :
    occupation (μ := μ) τ (rowForce E a i j)+innovationRate E τ a (.inl (i,j))=
      (∑ k, occupation (μ := μ) τ (rowMatrix E a i j k)*
        occupation (μ := μ) τ (fun t ω ↦ mindRelation (E.observed.path a t ω) i k))+
      ∑ k, occupation (μ := μ) τ (fun t ω ↦ rowMatrix E a i j k t ω*
        (mindRelation (E.observed.path a t ω) i k-
          occupation (μ := μ) τ (fun u ξ ↦ mindRelation (E.observed.path a u ξ) i k))) :=
  relation_covariance E τ a i j h hl hu hF hP hH hHW

omit [Countable J] in
/-- 18.11.10, L618 corrected actual-innovation form. P: every actual value
kind, content and horizon of a complete native encounter. H: equal actual
endpoint/start laws and its stated L1 drift/push/innovation holds; signed values
have no physical boundaries. C: the occupation mean of the entire nonlinear
III writer plus its actual original innovation mean rate is zero. The residual
contains all contents and D4 presence rates. A611's original innovation is
retained; no mean-zero condition is smuggled into the deterministic writer. -/
@[clause "18.11" 10]
theorem result_18_11_10_L618 (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a))
    (v : V a) (k : Fin (n a))
    (h : StationaryCoordinate E τ a (.inr (.inr (.inl (i,k,v)))))
    (hl : (E.normal.range a).lower (.inr (.inr (.inl (i,k,v))))=none)
    (hu : (E.normal.range a).upper (.inr (.inr (.inl (i,k,v))))=none) :
    occupation (μ := μ) τ (fun t ω ↦
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i)*
      (E.observed.member a).drift.η k*
      (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
          (E.observed.path a t ω) v) k)+
      innovationRate E τ a (.inr (.inr (.inl (i,k,v))))=0 :=
  value_occupation E τ a i v k h hl hu

end
end MindFormal.A617Market
