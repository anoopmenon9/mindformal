import MindFormal.Run.A617Choice.BankTransport
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

theorem quiet_trace (ρ r d : ℝ) :
    expConv ρ r (fun _ ↦ 0) d = Real.exp (-ρ * d) * r := by
  simp [expConv_eq]

theorem unequal_delay_reversal {ρ S U : ℝ} (hρ : 0 < ρ) (hU : 0 < U) (hSU : U < S) :
    ∃ d > 0, expConv ρ S (fun _ ↦ 0) d = U / 2 ∧
      expConv ρ S (fun _ ↦ 0) d < expConv ρ U (fun _ ↦ 0) 0 := by
  have harg : 1 < 2 * S / U := (lt_div_iff₀ hU).2 (by linarith)
  have hp : 0 < 2 * S / U := lt_trans zero_lt_one harg
  have he : expConv ρ S (fun _ ↦ 0) (Real.log (2 * S / U) / ρ) = U / 2 := by
    rw [quiet_trace]
    have hh : -ρ * (Real.log (2 * S / U) / ρ) = -Real.log (2 * S / U) := by
      field_simp
    rw [hh, Real.exp_neg, Real.exp_log hp]
    have hs : S ≠ 0 := ne_of_gt (hU.trans hSU)
    field_simp
  refine ⟨Real.log (2 * S / U) / ρ, div_pos (Real.log_pos harg) hρ, he, ?_⟩
  rw [he, quiet_trace]
  simp only [mul_zero, Real.exp_zero, one_mul]
  linarith

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 16.23.4: actual native D4 and both full bank equations transport
the states left by separate description episodes. Entering banks,
continuing full II/III writers and original innovations are retained;
no stationary bank, reset or zero write is assumed. In the expressly
one-trace linear-presence, zero-subsequent-comparison-activity corner,
delay discounts the retained coefficient by exp(-rho*d). Unequal delays
can reverse any initially positive S>U>0 advantage, explicitly to U/2.
The full native continuation instead keeps D4's actual convolution and
all writer changes; their finite calibration errors must be paid before
assigning the episode's advantage to a later common comparison. -/
@[clause "16.23" 4]
theorem result_16_23_4_L621
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (boundary : A648CenteredOccupation.NativeBoundaries E) :
    BankTransport E ∧
    (∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (l : Λ a) (t : ℝ≥0),
      mindTrace (E.observed.path a t ω) i l =
        expConv ((E.observed.member a).rate l) (mindTrace (E.observed.path a 0 ω) i l)
          (activityPath E a i ω) t) ∧
    (∀ ρ r d : ℝ, expConv ρ r (fun _ ↦ 0) d = Real.exp (-ρ * d) * r) ∧
    (∀ ρ S U : ℝ, 0 < ρ → 0 < U → U < S →
      ∃ d > 0, expConv ρ S (fun _ ↦ 0) d = U / 2 ∧
        expConv ρ S (fun _ ↦ 0) d < expConv ρ U (fun _ ↦ 0) 0) :=
  ⟨native_bank_transport E boundary, native_trace_solution E, quiet_trace,
    fun _ _ _ ↦ unequal_delay_reversal⟩

end
end MindFormal.A617Choice
