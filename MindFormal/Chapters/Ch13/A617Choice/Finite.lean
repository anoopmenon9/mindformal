import MindFormal.Run.A617Choice.Finite
import MindFormal.Tools.A617Choice.Utility
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- 16.12.9; ORDER L621, strict RT1.7 inner tests on the complete moving
noisy mind. T is the printed primitive finite continuation certificate:
full entering state and pool, both II writers, every III kind, D4, actual
original bracket caps, focus, actions, unfinished pulses and causal returns.
HeldRead evaluates the actual local guards on that complete box, including
every unoffered output. Its reference alone starts at rest; actual entering
uncertainty and innovations are charged in E. The actual carried release
is eligible at zero; needs exceed E. A strict raised own deadline and
raised-own/lowered-rival cross products give the actual native winner with
probability at least 1-Q. Zero-target rivals need no pair test. No desired
event, native answer, frozen coefficients, independence or innovation mean
is assumed. Neither the excluded exact OU passage law nor acquisition is
claimed here. No supplied steps. -/
@[clause "16.12" 9]
theorem result_16_12_9_L621
    (T : A595Finite.Template E a H) (D : HeldRead T.comparison)
    (slot : ℕ) (w : Fin (N a))
    (released : ∀ ω ∈ T.parameters.stream,
      E.observed.nativeRelease H ω a D.clock slot = 0)
    (offered : D.offered w = true)
    (deadline : D.need w + D.error < held D.ν (D.target w) H)
    (pair : ∀ j, j ≠ w → D.offered j = true → 0 < D.target j →
      (D.need w + D.error) * D.target j < (D.need j - D.error) * D.target w) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧ ∃ t ∈ Icc 0 (H : ℝ),
        (E.observed.records H ω a D.clock).val.val slot = (t, Sum.inl w) := by
  obtain ⟨good, hm, hp, hg⟩ := T.event
  exact ⟨good, hm, hp, fun ω hω ↦ ⟨hg ω hω,
    D.inner (hg ω hω) slot w (released ω (hg ω hω).stream) offered deadline pair⟩⟩

/-- 16.12.10; ORDER L621, weak RT1.7 outer tests. Under the same full
primitive certificate and eligible carried release, every actual native
winner on the single derived event satisfies the lowered own deadline and
lowered-own/raised-rival cross products. The proof uses the actual first
hit, its strict pre-hit guards and continuity, including tied hits and
zero-target rivals. This is a necessary test on the certificate event,
not an exact law or a sufficient weak-margin claim. All moving banks,
focus, clocks, returns, original noise and physical reflection remain in E.
No supplied conclusions or proof steps. -/
@[clause "16.12" 10]
theorem result_16_12_10_L621
    (T : A595Finite.Template E a H) (D : HeldRead T.comparison) (slot : ℕ)
    (released : ∀ ω ∈ T.parameters.stream,
      E.observed.nativeRelease H ω a D.clock slot = 0) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧ ∀ t w,
        (E.observed.nativeSearch H ω a D.clock slot).event = some (t, w) →
        D.offered w = true ∧ t ∈ Ioc 0 (H : ℝ) ∧
          D.need w - D.error ≤ held D.ν (D.target w) H ∧
          ∀ j, D.offered j = true →
            (D.need w - D.error) * D.target j ≤ (D.need j + D.error) * D.target w := by
  obtain ⟨good, hm, hp, hg⟩ := T.event
  exact ⟨good, hm, hp, fun ω hω ↦ ⟨hg ω hω, fun t w hh ↦
    D.outer (hg ω hω) slot w t (released ω (hg ω hω).stream) hh⟩⟩

/-- 16.12.11; ORDER L621, upper-score deferral on the complete native
continuation. Under T's primitive finite certificate and HeldRead's full
local guard bounds, all lowered requirements strictly above the endpoint
reference activities imply an empty actual native slot with probability
at least 1-Q. Monotonicity covers every earlier eligible time, with the
actual carried release retained; no reset or initially eligible fiction
is imposed. Unoffered outputs are excluded by their charged guards.
Equality at the deadline is not deferral. All writers, traces, positive
original noise, clocks, pulses and causal returns continue. No supplied steps. -/
@[clause "16.12" 11]
theorem result_16_12_11_L621
    (T : A595Finite.Template E a H) (D : HeldRead T.comparison) (slot : ℕ)
    (quiet : ∀ j, D.offered j = true → held D.ν (D.target j) H < D.need j - D.error) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧
        (E.observed.records H ω a D.clock).val.val slot = emptyActionSlot (Fin (N a)) := by
  obtain ⟨good, hm, hp, hg⟩ := T.event
  exact ⟨good, hm, hp, fun ω hω ↦ ⟨hg ω hω, D.defers (hg ω hω) slot quiet⟩⟩

/-- 16.12.15; ORDER L621, the strict utility-calibrated native race.
T and D retain the full moving experiment and its paid query/training
errors; the displayed independent delivered utility is U. The local
finite-dose/read calibration makes each positive requirement
bar-ell0-chi*U, with chi positive, and the query targets are equal.
Every offered rival has a utility gap exceeding twice the full score
error, the winner has a strict raised deadline, every unoffered output
is charged, and the literal carried clock is eligible. C: the actual
native act is the utility-best offered option on a derived event of
mass at least 1-Q. Also states RT1.16's exact unrestricted two-kind
calibration iff: each gain/loss finite-dose coefficient must separately
match the common utility scale. Thus unequal rates are not silently
merged; on a smaller delivery span only its restriction is needed.
This is conditional on that calibration and the finite certificate,
not a money-utility assumption or an unpriced acquisition assertion.
No optimizer, desired answer, mean identity or supplied step is used. -/
@[clause "16.12" 15]
theorem result_16_12_15_L621
    (T : A595Finite.Template E a H) (D : HeldRead T.comparison)
    (slot : ℕ) (w : Fin (N a)) (U : Fin (N a) → ℝ) (bar ell₀ χ : ℝ)
    (hχ : 0 < χ)
    (calibration : ∀ j, D.offered j = true → D.need j = bar - ell₀ - χ * U j)
    (targets : ∀ j, D.offered j = true → D.target j = D.target w)
    (released : ∀ ω ∈ T.parameters.stream,
      E.observed.nativeRelease H ω a D.clock slot = 0)
    (offered : D.offered w = true)
    (deadline : D.need w + D.error < held D.ν (D.target w) H)
    (margin : ∀ j, j ≠ w → D.offered j = true → 2 * D.error < χ * (U w - U j)) :
    (∃ good : Set Ω, MeasurableSet good ∧ 1 - T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧ ∃ t ∈ Icc 0 (H : ℝ),
        (E.observed.records H ω a D.clock).val.val slot = (t, Sum.inl w)) ∧
    (∀ γp γm dp dm wp wm : ℝ,
      (∀ x y : ℝ, γp * dp * x - γm * dm * y = χ * (wp * x - wm * y)) ↔
        γp * dp = χ * wp ∧ γm * dm = χ * wm) ∧
    (∀ j, j ≠ w → D.offered j = true → U j < U w) := by
  refine ⟨result_16_12_9_L621 T D slot w released offered deadline ?_,
    fun γp γm dp dm wp wm ↦ finite_dose_calibration γp γm dp dm χ wp wm, ?_⟩
  · intro j hj ho ht
    have hd : D.need w + D.error < D.need j - D.error := by
      rw [calibration w offered, calibration j ho]
      linarith [margin j hj ho]
    have hp := mul_lt_mul_of_pos_right hd ht
    rw [ ← targets j ho]
    exact hp
  · intro j hj ho
    have hp : 0 < χ * (U w - U j) :=
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) D.error_nonneg).trans_lt (margin j hj ho)
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hχ).mp hp)

end
end MindFormal.A617Choice
