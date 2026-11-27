import MindFormal.Example.AstraCarried.IdealActivity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

/-- The quiet native focus rule has already been derived. Consequently
changing the awareness read changes neither comparison activity nor its
full I/II/III/D4 solution when the dynamical parameters agree. -/
theorem reference_parameters_congr (C : Calendar N) (P Q : Parameters)
    (hPQ : P.toParameters = Q.toParameters) (z : PhysicalState N 1 Unit Unit) (H : ℝ≥0) :
    referencePath C P z H = referencePath C Q z H := by
  have hd : coefficients N P 1 = coefficients N Q 1 := by
    dsimp only [coefficients]
    rw [hPQ]
  have hy := referencePath_solution C P z H
  rw [hd] at hy
  have hz := referencePath_solution C Q z H
  obtain ⟨w,_,hu⟩ := physicalDrift_nonexplosion
    (gainComparison (coefficients N Q 1) 0)
    (gainComparison_regular _ (coefficientRegular N Q) 0)
    (fun _ ↦ by change (0 : ℝ) ≤ (Q.rate : ℝ); exact_mod_cast Q.rate_pos.le)
    H.coe_nonneg C.bound.coe_nonneg C.input (fun _ ↦ 0) C.measurable measurable_const
    (fun s _ ↦ C.bounded s) (fun s _ j ↦ C.nonnegative s j)
    (by intro s hs j; simp) z.val z.property 0 rfl (by intro s j l; rfl)
  exact (hu _ hy).trans (hu _ hz).symm

theorem idealActivity_parameters_congr (P Q : Parameters) (hPQ : P.toParameters = Q.toParameters)
    (W : RelationBank N) (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i)
    (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    idealActivity P W U hU a ha t = idealActivity Q W U hU a ha t := by
  have hh := reference_parameters_congr (Calendar.constant U hU) P Q hPQ
    ⟨seedState W a 0,seedState_physical W a 0 ha (fun _ ↦ le_rfl)⟩ ⟨t,ht⟩
  have he := congrArg (fun f ↦ mindActivity (f ⟨t,ht,le_rfl⟩)) hh
  simpa only [referencePath_eval,idealActivity] using he

end
end MindFormal.AstraCarried
