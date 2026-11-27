import MindTag
import MindFormal.Run.A648CenteredOccupation.CoordinateHolds
import MindFormal.Run.A617Market.WriterRows

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration A617Market
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

omit [Finite J] in
/-- RM1.6 / L642 / A652. P: the existing complete stationary native time
occupation, with its actual original Brownian rows, moving nonconstant gain,
both II terms, all predictions and actual returned input. H: integrable
state/full drift/regulator and equal endpoint laws, no physical W boundary;
the actual original stopped-expectation passage at the required horizon.
Supplied steps: none. Every stopped original-row mean is proved zero by
the installed stochastic integral theorem before the passage is taken.
C: the occupation mean of the entire gain-weighted II writer is zero.
No factor is moved outside an expectation, and no desired balance is a hold. -/
@[clause "19.27" 15]
theorem result_19_27_15_L642 (τ : Ω → ℝ≥0) (a : A) (i j : Fin (N a))
    (h : StationaryCoordinate E τ a (.inl (i,j)))
    (passage : A648CenteredOccupation.FirstMomentUnstopping E τ a (.inl (i,j)))
    (lower : (E.normal.range a).lower (.inl (i,j))=none)
    (upper : (E.normal.range a).upper (.inl (i,j))=none) :
    occupation (μ:=μ) τ (fun t ω ↦ writer E a t ω (.inl (i,j)))=0 := by
  have hb := A648CenteredOccupation.centered_balance E τ a (.inl (i,j)) h passage
  rw [pushRate_absent E τ a (.inl (i,j)) lower upper,add_zero] at hb
  exact hb

omit [Finite J] in
/-- RM1.6 / L642 / A652. P: the same complete stationary time occupation,
separately at every actual value kind v and horizon coordinate k. H: the
printed first moments/equal endpoint law and adequate original-row stopping
passage, unbounded signed value coordinates. Steps: none. C: the occupation
mean of the complete III writer is zero, including its nonlinear residual,
D4 presence derivatives, gain correlations, primary deliveries and all
vector components. Actual stopped original integrals are centered internally. -/
@[clause "19.27" 16]
theorem result_19_27_16_L642 (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a))
    (k : Fin (n a)) (v : V a)
    (h : StationaryCoordinate E τ a (.inr (.inr (.inl (i,k,v)))))
    (passage : A648CenteredOccupation.FirstMomentUnstopping E τ a (.inr (.inr (.inl (i,k,v)))))
    (lower : (E.normal.range a).lower (.inr (.inr (.inl (i,k,v))))=none)
    (upper : (E.normal.range a).upper (.inr (.inr (.inl (i,k,v))))=none) :
    occupation (μ:=μ) τ (fun t ω ↦ writer E a t ω (.inr (.inr (.inl (i,k,v)))))=0 := by
  have hb := A648CenteredOccupation.centered_balance E τ a _ h passage
  rw [pushRate_absent E τ a _ lower upper,add_zero] at hb
  exact hb

/-- RM1.6 / L642 / A652. P: the existing complete stationary time occupation
for D4 and integrable activity/trace. H: its printed state/drift/regulator
moments and equal endpoint laws. Steps: none. C: mean trace equals mean
activity. Admission proves the actual D4 loading and regulator zero; no
new mean-zero assumption, trace reset or held activity is introduced. -/
@[clause "19.27" 17]
theorem result_19_27_17_L642 (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a)) (l : Λ a)
    (h : StationaryCoordinate E τ a (.inr (.inr (.inr (i,l)))))
    (hx : OccupationIntegrable (μ:=μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hr : OccupationIntegrable (μ:=μ) τ (fun t ω ↦ mindTrace (E.observed.path a t ω) i l)) :
    occupation (μ:=μ) τ (fun t ω ↦ mindTrace (E.observed.path a t ω) i l)=
      occupation (μ:=μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i) :=
  (trace_occupation E τ a i l h hx hr).symm

omit [Finite J] in
/-- RM1.6 / L642 / A652. P: the same native stationary time occupation,
with positive mean duration and full target/activity moments. H: adequate
stopped-expectation passage for the actual activity row and no upper wall.
Steps: none. C: nu times mean activity minus mean complete target equals
the actual nonnegative physical zero-floor reflection rate. No reflection
term is discarded, nor is the nonlinear target evaluated at a mean state. -/
@[clause "19.27" 18]
theorem result_19_27_18_L642 (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a))
    (hτ : 0<durationMean (μ:=μ) τ)
    (h : StationaryCoordinate E τ a (.inr (.inl i)))
    (passage : A648CenteredOccupation.FirstMomentUnstopping E τ a (.inr (.inl i)))
    (upper : (E.normal.range a).upper (.inr (.inl i))=none)
    (hT : OccupationIntegrable (μ:=μ) τ (activityTarget E a i))
    (hx : OccupationIntegrable (μ:=μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i)) :
    (E.observed.member a).activity.ν*
      (occupation (μ:=μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i)-
        occupation (μ:=μ) τ (activityTarget E a i))=pushRate E τ a (.inr (.inl i)) ∧
      0≤pushRate E τ a (.inr (.inl i)) := by
  have hm := A648CenteredOccupation.innovation_mean_zero E τ a (.inr (.inl i)) passage
  have hb := activity_occupation E τ a i h hT hx
  simp only [innovationRate,hm,zero_div,add_zero] at hb
  dsimp only [EquationInstance.drift] at hb
  exact ⟨by linear_combination -hb,pushRate_nonnegative E τ hτ a _ upper⟩

end
end MindFormal.A640SharedReports
