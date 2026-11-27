import MindTag
import MindFormal.Run.A630GameLearning.Calendar

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A678NativeEncounter MindFormal.A630GameLearning.Sequential
open scoped NNReal

variable {Ω A J S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (τ : Ω → ℝ≥0) (retained : Ω × ℝ → S)
  (calendar : CalendarRealization E τ retained)
include calendar


/-- 19.31.8, SQ17.1; L701. P: the existing full native calendar occupation
with positive finite mean encounter duration. H: its stationary coordinate
moments, actual true-martingale innovation on the averaging interval, native
zero activity floors and unbounded W/v; f is the complete gain-weighted II
writer read, with both writers and every correlated product. Supplied steps:
none. C: its calendar mean is zero. Centering is derived from conditional
martingale expectations of the original native innovation, never assumed.
IV/V, actual receipts and moving gain remain inside the native writer. -/
@[clause "19.31" 8]
theorem result_19_31_8_L701 (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (T : ℝ≥0) (i j : Fin (N a))
    (H : A617Judgment.StationaryMoments E a T (.inl (i, j)))
    (hm : TrueNoise E a T (.inl (i, j))) (f : ((((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) × S) → ℝ)) (hf : Measurable f)
    (read : ∀ ω, f (occupationState E retained (ω, 0)) =
      A652JudgmentBalance.relationWriter E a i j 0 ω) :
    (∫ z, f z ∂nativeOccupation E τ retained) = 0 := by
  rw [calendar_read E τ retained calendar f hf]
  simp_rw [read]
  exact relation_centered E boundary a T i j H hm

/-- 19.31.9, SQ17.1; L701. P: the same full native calendar occupation.
H: its printed stationary moments and true native martingale on the averaging
interval, for arbitrary content, value kind AND horizon. f is the actual
presence times rate times nonlinear response of the full received residual.
Supplied steps: none. C: that complete III write has zero calendar mean;
no scalar reward, independent factorization, reference mean or UI hold replaces
it. Actual original innovation centering is derived and unbounded values have
no artificial regulator. -/
@[clause "19.31" 9]
theorem result_19_31_9_L701 (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (T : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (H : A617Judgment.StationaryMoments E a T (.inr (.inr (.inl (i, k, v)))))
    (hm : TrueNoise E a T (.inr (.inr (.inl (i, k, v)))))
    (f : ((((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) × S) → ℝ)) (hf : Measurable f)
    (read : ∀ ω, f (occupationState E retained (ω, 0)) =
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a 0 ω) i) *
      (E.observed.member a).drift.η k * (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
          (E.observed.path a 0 ω) v) k) :
    (∫ z, f z ∂nativeOccupation E τ retained) = 0 := by
  rw [calendar_read E τ retained calendar f hf]
  simp_rw [read]
  exact value_centered E boundary a T i k v H hm

/-- 19.31.10, SQ17.1; L701. P: every trace rate in the complete native
stationary calendar occupation. H: printed activity/trace moments and actual
coordinate stationarity. Supplied steps: none. C: trace and activity calendar
means agree. D4's original zero stochastic loading and zero push derive its
innovation centering; no noisy-coordinate mean or desired trace equality is
supplied. Positive finite encounter mean and occupation weighting are retained. -/
@[clause "19.31" 10]
theorem result_19_31_10_L701 [Countable J] (a : A) (T : ℝ≥0)
    (i : Fin (N a)) (l : Λ a)
    (Hx : A617Judgment.StationaryMoments E a T (.inr (.inl i)))
    (Hr : A617Judgment.StationaryMoments E a T (.inr (.inr (.inr (i, l)))))
    (fx fr : ((((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) × S) → ℝ)) (hfx : Measurable fx) (hfr : Measurable fr)
    (readx : ∀ ω, fx (occupationState E retained (ω, 0)) = mindActivity (E.observed.path a 0 ω) i)
    (readr : ∀ ω, fr (occupationState E retained (ω, 0)) = mindTrace (E.observed.path a 0 ω) i l) :
    (∫ z, fr z ∂nativeOccupation E τ retained) = ∫ z, fx z ∂nativeOccupation E τ retained := by
  rw [calendar_read E τ retained calendar fr hfr, calendar_read E τ retained calendar fx hfx]
  simp_rw [readr, readx]
  exact A652JudgmentBalance.trace_balance E a T i l Hx Hr

/-- 19.31.11, SQ17.1; L701. P: actual reflected I in the full stationary
calendar occupation. H: printed moments, true native martingale on the
averaging interval, physical lower activity wall zero and no upper wall.
Supplied steps: none. C: nu times mean activity minus complete target equals
the nonnegative actual reflection rate. Native pulses, normalization and
receipts remain in that target; no localization wall or omitted floor term. -/
@[clause "19.31" 11]
theorem result_19_31_11_L701 (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (T : ℝ≥0) (i : Fin (N a))
    (H : A617Judgment.StationaryMoments E a T (.inr (.inl i)))
    (hm : TrueNoise E a T (.inr (.inl i)))
    (fx fT : ((((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) × S) → ℝ)) (hfx : Measurable fx) (hfT : Measurable fT)
    (readx : ∀ ω, fx (occupationState E retained (ω, 0)) = mindActivity (E.observed.path a 0 ω) i)
    (readT : ∀ ω, fT (occupationState E retained (ω, 0)) = A617Market.activityTarget E a i 0 ω) :
    (E.observed.member a).drift.activity.ν *
      ((∫ z, fx z ∂nativeOccupation E τ retained) - ∫ z, fT z ∂nativeOccupation E τ retained) =
        A652JudgmentBalance.reflectionRate E a T i ∧
      0 ≤ A652JudgmentBalance.reflectionRate E a T i := by
  rw [calendar_read E τ retained calendar fx hfx, calendar_read E τ retained calendar fT hfT]
  simp_rw [readx, readT]
  exact activity_centered E boundary a T i H hm

end
end MindFormal.A630GameLearning
