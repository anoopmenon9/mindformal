import MindFormal.Run.AstraCarried.Continuation
import MindFormal.Run.AstraCarried.GainComparison

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Full learning during a finite read is paid with a uniform-in-gain
coefficient constant. The comparison solves I, III and D4 with its bank
held; the actual path solves both II writers with positive gain. The bill
contains the complete unit-gain drift bound, so no predictor is omitted. -/
theorem slow_learning_corridor {H : ℝ} (hH : 0 ≤ H)
    (d : MindDriftData (Fin N) n T Λ) (hd : PhysicalCoefficientRegularity d)
    {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (u q : ℝ → Fin N → ℝ) (a b : MindState (Fin N) n T Λ)
    (w x y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hx : PhysicalFixedSolution hH (gainComparison d m) u q a w x)
    (hy : PhysicalFixedSolution hH (gainComparison d 0) u q b 0 y)
    {U B R dstart dnoise : ℝ}
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hds : 0 ≤ dstart) (hdn : 0 ≤ dnoise)
    (hu : ∀ t ∈ Icc 0 H, ‖u t‖ ≤ U)
    (hun : ∀ t ∈ Icc 0 H, 0 ≤ u t)
    (hq : ∀ t ∈ Icc 0 H, ∀ i, q t i ∈ ({0, 1} : Set ℝ))
    (hyB : ∀ t, ‖y t‖ ≤ B)
    (hstart : ‖a - b‖ ≤ dstart) (hnoise : ∀ t, ‖w t‖ ≤ dnoise)
    (hclose : 2 * (dstart + dnoise + m *
        fullBoxDriftBound (gainComparison d 1) (gainComparison_regular d hd 1) U B * H) *
      Real.exp (2 * (fullBoxLipschitz (gainComparison d 1)
        (gainComparison_regular d hd 1) U (B + R) : ℝ) * H) < R) :
    ∀ t, ‖x t - y t‖ < R := by
  let K := fullBoxLipschitz (gainComparison d 1)
    (gainComparison_regular d hd 1) U (B + R)
  let F := fullBoxDriftBound (gainComparison d 1) (gainComparison_regular d hd 1) U B
  have hF : 0 ≤ F := fullBoxDriftBound_nonneg _ _ hU hB
  have hdef (t : HorizonTime H) :
      ‖assembledDrift (gainComparison d m) (u t) (q t) (y t) -
        assembledDrift (gainComparison d 0) (u t) (q t) (y t)‖ ≤ m * F := by
    apply (gainComparison_defect d hm.le (u t) (q t) (y t)).trans
    exact mul_le_mul_of_nonneg_left (physicalDrift_box_bound _ _ hU hB
      (u t) (q t) (y t) (hu t t.2) (binary_array_norm _ (hq t t.2))
      (hyB t) (hun t t.2) (hq t t.2) (hy.2.1 t).2) hm.le
  have hb (t : HorizonTime H) : (∫ s in (0 : ℝ)..(t : ℝ), m * F) ≤ m * F * H := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    nlinarith [mul_nonneg hm.le hF, t.2.2]
  have h := continuation_corridor hH _ _ u q a b w x y hx hy K hR hds hdn
    (by positivity : 0 ≤ m * F * H)
    (fun t ↦ gainComparison_lipschitz d hd hm.le hm1 (u t) (q t)
      (hu t t.2) (hun t t.2) (hq t t.2)) hyB hstart hnoise
    (fun _ ↦ m * F) intervalIntegrable_const hdef hb hclose
  exact fun t ↦ (h t).2

end
end MindFormal.AstraCarried
