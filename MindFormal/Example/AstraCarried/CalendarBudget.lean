import MindFormal.Example.AstraCarried.CalendarComparison
import MindFormal.Example.AstraCarried.CalendarTrace
import MindFormal.Tools.AstraCarried.SmoothCalendar

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N : ℕ}

theorem calendarDefect_linear (P : Parameters) (X K dx dr : ℝ) :
    calendarDefect (N := N) P X K dx dr =
      ((P.m : ℝ) * ((1 / 10) * X * K + (9 / 10) * X + (9 / 10) * K)) * dx +
      ((P.m : ℝ) * ((1 / 10) * N * K * X + (9 / 10) * X)) * dr := by
  unfold calendarDefect
  ring

theorem calendarDefect_mono (P : Parameters) {X K dx dr dx' dr' : ℝ}
    (hX : 0 ≤ X) (hK : 0 ≤ K) (hx : dx ≤ dx') (hr : dr ≤ dr') :
    calendarDefect (N := N) P X K dx dr ≤ calendarDefect (N := N) P X K dx' dr' := by
  have hm : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
  rw [calendarDefect_linear, calendarDefect_linear]
  gcongr

theorem l1Difference_integrable {H : ℝ} {x a : ℝ → Fin N → ℝ}
    (hx : ∀ i, IntervalIntegrable (fun t ↦ x t i) volume 0 H)
    (ha : ∀ i, IntervalIntegrable (fun t ↦ a t i) volume 0 H) :
    IntervalIntegrable (fun t ↦ l1Difference (x t) (a t)) volume 0 H := by
  convert IntervalIntegrable.sum Finset.univ
    (fun i _ ↦ (hx i |>.sub (ha i)).abs) using 1
  funext t
  simp [l1Difference]

theorem l1Difference_integral {H D : ℝ} {x a : ℝ → Fin N → ℝ}
    (hx : ∀ i, IntervalIntegrable (fun t ↦ x t i) volume 0 H)
    (ha : ∀ i, IntervalIntegrable (fun t ↦ a t i) volume 0 H)
    (hb : ∀ i, (∫ t in (0 : ℝ)..H, |x t i - a t i|) ≤ D) :
    (∫ t in (0 : ℝ)..H, l1Difference (x t) (a t)) ≤ N * D := by
  unfold l1Difference
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (hx i |>.sub (ha i)).abs)]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hb i)

/-- The complete source error bill, with all switching and D4 tails
included. Its dependence on the positive learning gain is explicit. -/
theorem smooth_calendar_defect_budget {K₀ : Type*} [Fintype K₀]
    (P : Parameters) {κ H X K : ℝ} (hκ : 0 < κ) (hH : 0 ≤ H)
    (hX : 0 ≤ X) (hK : 0 ≤ K)
    (cut : K₀ → ℝ) (jump : K₀ → Fin N → ℝ) (hc : ∀ k, 0 ≤ cut k) :
    let x := smoothCalendar κ cut jump
    let r := calendarTrace P x
    let a := Page.stepSignal cut jump
    let V := Page.jumpVariation cut jump H
    IntervalIntegrable (fun t ↦ calendarDefect (N := N) P X K
      (l1Difference (x t) (a t)) (l1Difference (r t) (a t))) volume 0 H ∧
    ∀ t ∈ Icc 0 H,
      (∫ s in (0 : ℝ)..t, calendarDefect (N := N) P X K
        (l1Difference (x s) (a s)) (l1Difference (r s) (a s))) ≤
      calendarDefect (N := N) P X K (N * (V / κ))
        (N * (V / κ + V / (P.rate : ℝ))) := by
  let x := smoothCalendar κ cut jump
  let r := calendarTrace P x
  let a := Page.stepSignal cut jump
  let V := Page.jumpVariation cut jump H
  have hm : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
  have hl : 0 < (P.rate : ℝ) := by exact_mod_cast P.rate_pos
  have hx : Continuous x :=
    continuous_pi fun i ↦ (smoothCalendar_lipschitz hκ.le cut jump i).continuous
  have hr : Continuous r := calendarTrace_continuous P hx
  have hxi (i : Fin N) : IntervalIntegrable (fun t ↦ x t i) volume 0 H :=
    (continuous_apply i |>.comp hx).intervalIntegrable 0 H
  have hri (i : Fin N) : IntervalIntegrable (fun t ↦ r t i) volume 0 H :=
    (continuous_apply i |>.comp hr).intervalIntegrable 0 H
  have hai (i : Fin N) : IntervalIntegrable (fun t ↦ a t i) volume 0 H :=
    Page.stepSignal_integrable cut jump i 0 H
  have hdx := l1Difference_integrable hxi hai
  have hdr := l1Difference_integrable hri hai
  have hb (i : Fin N) := smoothCalendar_budgets hκ hl hH cut jump hc i
  have hbx := l1Difference_integral hxi hai (fun i ↦ (hb i).1)
  have hbr := l1Difference_integral hri hai (fun i ↦ (hb i).2)
  let A := (P.m : ℝ) * ((1 / 10) * X * K + (9 / 10) * X + (9 / 10) * K)
  let B := (P.m : ℝ) * ((1 / 10) * N * K * X + (9 / 10) * X)
  let d := fun t ↦ calendarDefect (N := N) P X K
    (l1Difference (x t) (a t)) (l1Difference (r t) (a t))
  have he : d = fun t ↦ A * l1Difference (x t) (a t) +
      B * l1Difference (r t) (a t) := by
    funext t
    exact calendarDefect_linear P X K _ _
  have hdi : IntervalIntegrable d volume 0 H := by
    rw [he]
    exact (hdx.const_mul A).add (hdr.const_mul B)
  have htotal : (∫ t in (0 : ℝ)..H, d t) ≤
      calendarDefect (N := N) P X K (N * (V / κ))
        (N * (V / κ + V / (P.rate : ℝ))) := by
    rw [he, intervalIntegral.integral_add (hdx.const_mul A) (hdr.const_mul B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      calendarDefect_linear]
    exact add_le_add (mul_le_mul_of_nonneg_left hbx (by dsimp [A]; positivity))
      (mul_le_mul_of_nonneg_left hbr (by dsimp [B]; positivity))
  refine ⟨hdi, ?_⟩
  intro t ht
  apply le_trans ?_ htotal
  apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 _ hdi
  filter_upwards with s
  dsimp [d, calendarDefect]
  have hx0 := l1Difference_nonneg (x s) (a s)
  have hr0 := l1Difference_nonneg (r s) (a s)
  positivity

end
end MindFormal.AstraCarried
