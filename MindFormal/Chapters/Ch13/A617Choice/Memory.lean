import MindFormal.Run.A617Choice.Memory
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def traceEnvelope (a : A) (i : Fin (N a)) (ω : Ω) (t : ℝ≥0)
    (b : ℝ) (error : ℝ → ℝ) (l : Λ a) : ℝ :=
  Real.exp (-(E.observed.member a).rate l * t) *
    |mindTrace (E.observed.path a 0 ω) i l - b| +
  (E.observed.member a).rate l * ∫ s in 0..(t : ℝ),
    Real.exp (-(E.observed.member a).rate l * ((t : ℝ) - s)) * error s

/-- 16.21.4, DW1.4--DW1.6 on the original complete continuation.
D4's actual zero stochastic row gives the exact solution for every trace
and time on one full-measure event. The entering trace is retained and
discounted, including when the described gamble has not been played.
An integrable activity error gives the retained error envelope. A
containing-box Lipschitz presence and a positive fixed unit then give
the stated maximum-norm substitution bound. Equality at settled diagonal
traces is equivalent to diagonal calibration, without global linearity.
No mean-zero or desired learning/read conclusion is a premise. -/
@[clause "16.21" 4]
theorem result_16_21_4_L621 :
    (∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (t : ℝ≥0),
      (∀ l, mindTrace (E.observed.path a t ω) i l =
        expConv ((E.observed.member a).rate l) (mindTrace (E.observed.path a 0 ω) i l)
          (activityPath E a i ω) t) ∧
      (∀ (b : ℝ) (error : ℝ → ℝ), IntervalIntegrable error volume 0 (t : ℝ) →
        (∀ s ∈ Icc 0 (t : ℝ), |activityPath E a i ω s - b| ≤ error s) →
        (∀ l, |mindTrace (E.observed.path a t ω) i l - b| ≤
          traceEnvelope E a i ω t b error l) ∧
        (∀ (box : Set (Λ a → ℝ)) (K : ℝ≥0) (χ R : ℝ),
          LipschitzOnWith K (E.observed.member a).presence box →
          mindTrace (E.observed.path a t ω) i ∈ box → (fun _ ↦ b) ∈ box →
          0 < (E.observed.member a).presence (fun _ ↦ χ) → 0 ≤ R →
          (∀ l, traceEnvelope E a i ω t b error l ≤ R) →
          |(E.observed.member a).presence (mindTrace (E.observed.path a t ω) i) /
              (E.observed.member a).presence (fun _ ↦ χ) -
            (E.observed.member a).presence (fun _ ↦ b) /
              (E.observed.member a).presence (fun _ ↦ χ)| ≤
            (K : ℝ) / (E.observed.member a).presence (fun _ ↦ χ) * R))) ∧
    (∀ a χ z, 0 < (E.observed.member a).presence (fun _ ↦ χ) →
      ((E.observed.member a).presence (fun _ ↦ χ * z) /
        (E.observed.member a).presence (fun _ ↦ χ) = z ↔
       (E.observed.member a).presence (fun _ ↦ χ * z) =
        z * (E.observed.member a).presence (fun _ ↦ χ))) := by
  constructor
  · filter_upwards [native_trace_solution E, native_trace_error E] with ω hs he a i t
    refine ⟨fun l ↦ hs a i l t, ?_⟩
    intro b error hi hb
    have hr (l : Λ a) := he a i l t b error hi hb
    refine ⟨hr, ?_⟩
    intro box K χ R hc hbox hdiag hu hR henv
    exact presence_substitution hc hbox hdiag hu hR (fun l ↦ (hr l).trans (henv l))
  · intro a χ z hu
    exact diagonal_calibration (E.observed.member a).presence χ hu z

/-- 16.21.5, DW1.7 for the expressly linear presence and held comparison,
with zero entering activity/traces. The settled unit is chi times the
sum of the nonnegative linear weights. Both distinct and equal positive
trace-rate branches are explicit. Removing their weighted finite-time
factor requires its separately calibrated positive matched-exposure
unit. This is the comparison calculation; it does not set the original
noisy activity innovation to zero or assert acquisition. -/
@[clause "16.21" 5]
theorem result_16_21_5_L621 {L : Type*} [Fintype L]
    (w ρ : L → ℝ) (ν χ j t : ℝ) (hρ : ∀ l, 0 < ρ l)
    (hχ : 0 < χ) (hw : ∀ l, 0 ≤ w l) (hsum : 0 < ∑ l, w l) :
    (∑ l, w l * expConv (ρ l) 0 (held ν (χ * j)) t) / (χ * ∑ l, w l) =
      j * (∑ l, w l * temporalExposure ν (ρ l) t) / (∑ l, w l) ∧
    (∀ l, (ρ l = ν → temporalExposure ν (ρ l) t =
        1 - (1 + ν * t) * Real.exp (-ν * t)) ∧
      (ρ l ≠ ν → temporalExposure ν (ρ l) t =
        1 - (ρ l * Real.exp (-ν * t) - ν * Real.exp (-ρ l * t)) / (ρ l - ν))) ∧
    (∀ unit : ℝ, 0 < unit → unit = χ * ∑ l, w l * temporalExposure ν (ρ l) t →
      (∑ l, w l * expConv (ρ l) 0 (held ν (χ * j)) t) / unit = j) ∧
    0 ≤ ∑ l, w l := by
  refine ⟨linear_exposure w ρ ν χ j t hρ hχ hsum, ?_, ?_, ?_⟩
  · intro l
    exact ⟨fun h ↦ by simp [temporalExposure, h], fun h ↦ by simp [temporalExposure, h]⟩
  · intro unit hu he
    have hn : (∑ l, w l * expConv (ρ l) 0 (held ν (χ * j)) t) = j * unit := by
      simp_rw [filtered_held ν _ (χ * j) t (hρ _)]
      rw [he, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hn, mul_div_cancel_right₀ j hu.ne']
  · exact Finset.sum_nonneg fun l _ ↦ hw l

end
end MindFormal.A617Choice
