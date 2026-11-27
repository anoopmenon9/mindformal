import MindFormal.Example.AstraCarried.CalendarComparison
import MindFormal.Tools.AstraCarried.BlockRow

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N : ℕ}

/-- A complete affine block, including every inactive receiver and every
absent predictor. The entering bank is carried into the formula. -/
def heldBank (P : Parameters) (a : Fin N → ℝ) (W₀ : RelationBank N)
    (t : ℝ) : RelationBank N := fun ij ↦
  coholdRow P.m (9 / 10) 0 (a ij.1) a (fun j ↦ W₀ (ij.1, j)) t ij.2

theorem heldBank_zero (P : Parameters) (a : Fin N → ℝ) (W₀ : RelationBank N) :
    heldBank P a W₀ 0 = W₀ := by
  ext ij
  exact congrFun (coholdRow_zero P.m (9 / 10) 0 (a ij.1) a
    (fun j ↦ W₀ (ij.1, j))) ij.2

theorem heldBank_hasDerivAt (P : Parameters) (a : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hA : 0 < ∑ i, a i ^ 2) (W₀ : RelationBank N) (t : ℝ) :
    HasDerivAt (heldBank P a W₀)
      (calendarRelation P (fun _ ↦ a) (fun _ ↦ a) (fun _ ↦ 0) t
        (heldBank P a W₀ t)) t := by
  rw [hasDerivAt_pi]
  intro ij
  have hd : (1 - (9 / 10 : ℝ)) * ∑ i, a i ^ 2 + (9 / 10) * a ij.1 ≠ 0 := by
    have := ha ij.1
    positivity
  have h := (hasDerivAt_pi.mp (coholdRow_hasDerivAt (P.m : ℝ) (9 / 10) 0 (a ij.1) a
    (fun j ↦ W₀ (ij.1, j)) t hA hd)) ij.2
  change HasDerivAt (fun s ↦ heldBank P a W₀ s ij) _ t at h
  convert h using 1
  simp only [calendarRelation, Pi.zero_apply, Pi.add_apply, coholdLoss_apply,
    coholdSource]
  have he : (∑ l, heldBank P a W₀ t (ij.1, l) * a l) =
      ∑ l, a l * coholdRow P.m (9 / 10) 0 (a ij.1) a
        (fun j ↦ W₀ (ij.1, j)) t l := by
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _
  rw [he]
  change _ = _
  simp only [heldBank]
  ring

theorem heldBank_continuous (P : Parameters) (a : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hA : 0 < ∑ i, a i ^ 2) (W₀ : RelationBank N) :
    Continuous (heldBank P a W₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (heldBank_hasDerivAt P a ha hA W₀ t).continuousAt

theorem heldBank_integral (P : Parameters) (a : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hA : 0 < ∑ i, a i ^ 2) (W₀ : RelationBank N) (t : ℝ) :
    heldBank P a W₀ t = W₀ + ∫ s in (0 : ℝ)..t,
      calendarRelation P (fun _ ↦ a) (fun _ ↦ a) (fun _ ↦ 0) s
        (heldBank P a W₀ s) := by
  have hc : Continuous (fun s ↦ calendarRelation P (fun _ ↦ a) (fun _ ↦ a)
      (fun _ ↦ 0) s (heldBank P a W₀ s)) :=
    (calendarRelation_continuous P continuous_const continuous_const continuous_const).comp
      (continuous_id.prodMk (heldBank_continuous P a ha hA W₀))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ heldBank_hasDerivAt P a ha hA W₀ s) (hc.intervalIntegrable 0 t)
  rw [heldBank_zero] at hi
  rw [hi]
  abel

end
end MindFormal.AstraCarried
