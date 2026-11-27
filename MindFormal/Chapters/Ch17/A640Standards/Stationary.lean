import MindTag
import MindFormal.Run.A617Market.WriterRows

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Standards
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration A617Market
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Countable J] in
/-- UO1.2 / ORDER L641, relation balance on the complete native offer/return cycle.
The endpoint law and L1 holds are those of the stationary protocol, not an
assertion that one exists. The actual original innovation has zero expected
cycle increment as explicitly required in paragraph 3; stationarity alone
does not imply this premise. The gain-weighted full matrix product includes
both II writers, every residual, the whole relation row and current activity.
There is no physical relation boundary. -/
@[clause "19.22" 11]
theorem result_19_22_11_L641 (τ : Ω → ℝ≥0) (a : A) (i j : Fin (N a))
    (h : StationaryCoordinate E τ a (.inl (i,j)))
    (hl : (E.normal.range a).lower (.inl (i,j))=none)
    (hu : (E.normal.range a).upper (.inl (i,j))=none)
    (hF : OccupationIntegrable (μ := μ) τ (rowForce E a i j))
    (hP : OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k))
    (hnoise : (∫ ω, coordinateInnovation E a (.inl (i,j)) (τ ω) ω ∂μ)=0) :
    occupation (μ := μ) τ (rowForce E a i j)=
      occupation (μ := μ) τ
        (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k) := by
  simpa only [innovationRate,hnoise,zero_div,add_zero] using
    relation_occupation E τ a i j h hl hu hF hP

omit [Countable J] in
/-- UO1.2 / ORDER L641, separately for every content, value kind and forecast horizon.
Equal incoming/outgoing laws, the displayed L1 cycle holds, no value boundary,
and zero mean of this actual original innovation give zero occupation mean
of the complete III writer. The residual retains all D4 presence derivatives,
all values and the actual causal delivery. No scalar net reward or response
of a mean is substituted. -/
@[clause "19.22" 12]
theorem result_19_22_12_L641 (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a))
    (v : V a) (k : Fin (n a))
    (h : StationaryCoordinate E τ a (.inr (.inr (.inl (i,k,v)))))
    (hl : (E.normal.range a).lower (.inr (.inr (.inl (i,k,v))))=none)
    (hu : (E.normal.range a).upper (.inr (.inr (.inl (i,k,v))))=none)
    (hnoise : (∫ ω, coordinateInnovation E a (.inr (.inr (.inl (i,k,v)))) (τ ω) ω ∂μ)=0) :
    occupation (μ := μ) τ (fun t ω ↦
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i)*
      (E.observed.member a).drift.η k*
      (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
          (E.observed.path a t ω) v) k)=0 := by
  simpa only [innovationRate,hnoise,zero_div,add_zero] using
    value_occupation E τ a i v k h hl hu

/-- UO1.2 / ORDER L641, D4 occupation balance on the actual native cycle. The stationary
trace endpoint law and the stated L1 integrals imply equality of trace and
activity occupation means, for every trace rate. Admission proves that the
trace original innovation and physical push vanish; no zero-mean premise for
the noisy activity is used. -/
@[clause "19.22" 13]
theorem result_19_22_13_L641 (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a)) (l : Λ a)
    (h : StationaryCoordinate E τ a (.inr (.inr (.inr (i,l)))))
    (hx : OccupationIntegrable (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hr : OccupationIntegrable (μ := μ) τ (fun t ω ↦ mindTrace (E.observed.path a t ω) i l)) :
    occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i)=
      occupation (μ := μ) τ (fun t ω ↦ mindTrace (E.observed.path a t ω) i l) :=
  trace_occupation E τ a i l h hx hr

omit [Countable J] in
/-- UO1.2 / ORDER L641, activity balance with its actual zero-floor regulator rate.
On the stationary native cycle, the L1 occupation holds and zero mean of the
actual innovation give nu times target-minus-activity occupation plus the
actual floor-push rate equal to zero. Positive mean duration and no upper
activity wall give nonnegative push rate. Full normalization, both native
clocks, unfinished attention, evolving relations/values and returned input
remain in the target; mean activity need not equal mean target. -/
@[clause "19.22" 49]
theorem result_19_22_49_L641 (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a))
    (hτ : 0 < durationMean (μ := μ) τ)
    (h : StationaryCoordinate E τ a (.inr (.inl i)))
    (hu : (E.normal.range a).upper (.inr (.inl i))=none)
    (hT : OccupationIntegrable (μ := μ) τ (activityTarget E a i))
    (hx : OccupationIntegrable (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hnoise : (∫ ω, coordinateInnovation E a (.inr (.inl i)) (τ ω) ω ∂μ)=0) :
    (E.observed.member a).drift.activity.ν*
      (occupation (μ := μ) τ (activityTarget E a i)-
        occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i))+
      pushRate E τ a (.inr (.inl i))=0 ∧ 0 ≤ pushRate E τ a (.inr (.inl i)) := by
  refine ⟨?_,pushRate_nonnegative E τ hτ a _ hu⟩
  simpa only [innovationRate,hnoise,zero_div,add_zero] using
    activity_occupation E τ a i h hT hx

end
end MindFormal.A640Standards
