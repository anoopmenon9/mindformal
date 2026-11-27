import MindFormal.Tools.A617Market.Information

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A630GameLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory Page
open scoped ENNReal

variable {X Y R : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Arbitrary latent spaces and randomized record-only updates. Parameters,
the entering latent distribution, and the response kernel are common. -/
def learnerState (initial : Measure X) (update : ℕ→R→Kernel X X) (record : R) : ℕ→Measure X
  | 0 => initial
  | n+1 => update n record ∘ₘ learnerState initial update record n

theorem learnerState_equal (initial : Measure X) (update : ℕ→R→Kernel X X)
    {r s : R} (h : r=s) (n : ℕ) :
    learnerState initial update r n=learnerState initial update s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change update n r ∘ₘ learnerState initial update r n=update n s ∘ₘ learnerState initial update s n
    rw [ih,h]

theorem record_only_response (initial : Measure X) (update : ℕ→R→Kernel X X)
    (response : R→Kernel X Y) {r s : R} (h : r=s) (n : ℕ) :
    response r ∘ₘ learnerState initial update r n=
      response s ∘ₘ learnerState initial update s n := by
  rw [learnerState_equal initial update h n,h]

theorem tv_symmetric (P Q : Measure Y) : totalVariation P Q=totalVariation Q P := by
  unfold totalVariation
  congr 1
  ext r
  simp only [abs_sub_comm]

/-- A test event of the complete next record gives the minimax TV floor;
the predictor is unrestricted apart from being common to the two arms. -/
theorem common_prediction_floor (P Q prediction : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure prediction]
    (event : Set Y) (hm : MeasurableSet event) {e : ℝ}
    (hp : 1-e≤P.real event) (hq : Q.real event≤e) :
    1/2-e ≤ max (totalVariation P prediction) (totalVariation Q prediction) := by
  have hsep : 1-2*e≤totalVariation P Q :=
    (by linarith : 1-2*e≤P.real event-Q.real event).trans
      ((le_abs_self _).trans ((totalVariation_attained P Q).2 event hm))
  have ht := A617Market.totalVariation_triangle P prediction Q
  rw [tv_symmetric prediction Q] at ht
  linarith [le_max_left (totalVariation P prediction) (totalVariation Q prediction),
    le_max_right (totalVariation P prediction) (totalVariation Q prediction)]

theorem expectation_lower (P : Measure Y) [IsProbabilityMeasure P]
    (f : Y→ℝ) (hm : Measurable f) (hb : ∀ y,f y∈Icc (0:ℝ) 1)
    (event : Set Y) (hevent : MeasurableSet event) {c : ℝ}
    (hl : ∀ y∈event,c≤f y) :
    c*P.real event≤∫ y,f y ∂P := by
  have hi : Integrable f P := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (.of_forall fun y ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (hb y).1];exact (hb y).2)
  have hci : Integrable (event.indicator (fun _ : Y ↦ c)) P :=
    (integrable_const c).indicator hevent
  have hh := integral_mono_ae hci hi (.of_forall fun y ↦ by
    by_cases hy : y∈event
    · simpa only [indicator_of_mem hy] using hl y hy
    · simpa only [indicator_of_notMem hy] using (hb y).1)
  simpa only [integral_indicator hevent,integral_const,smul_eq_mul,Measure.real,
    Measure.restrict_apply_univ,mul_comm] using hh

end
end MindFormal.A630GameLearning
