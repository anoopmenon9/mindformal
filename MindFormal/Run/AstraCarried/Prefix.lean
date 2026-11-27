import MindFormal.Run.PhysicalCausality
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Full-state prefix causality, stated on the already constructed global
histories. No record or state is replaced at the cut. -/
theorem global_prefix_state {N n : ℕ} (R S : PhysicalGlobalData N n Unit Unit)
    (H : ℝ≥0) (c : HorizonTime (H : ℝ))
    (u v : ℝ → Fin N → ℝ) (U : ℝ≥0) (hv : Measurable v)
    (hvB : ∀ t, ‖v t‖ ≤ U) (hvn : ∀ t i, 0 ≤ v t i)
    (hinput : EqOn u v (Ico 0 (c : ℝ)))
    (hd : S.data = R.data) (hs : S.start = R.start)
    (hw : (R.toFinite H).driver = (S.toFinite H).driver)
    (hx : PhysicalFixedSolution H.coe_nonneg R.data u (fun _ ↦ 0) R.start.val
      (R.toFinite H).driver ((R.toFinite H).response (R.toFinite H).coupledHistory))
    (hy : PhysicalFixedSolution H.coe_nonneg S.data v (fun _ ↦ 0) S.start.val
      (S.toFinite H).driver ((S.toFinite H).response (S.toFinite H).coupledHistory)) :
    ∀ t ∈ Icc 0 (c : ℝ), R.state t = S.state t := by
  let A := R.toFinite H
  let B := S.toFinite H
  rw [hd,hs,← hw] at hy
  have hp := physicalSolution_prefix_causal R.data R.regular R.rate_nonneg
    H.coe_nonneg U.coe_nonneg c u (fun _ ↦ 0) v (fun _ ↦ 0)
    hv measurable_const (fun t _ ↦ hvB t) (fun t _ i ↦ hvn t i)
    (by intro t ht i; exact Or.inl rfl) hinput (fun _ _ ↦ rfl)
    R.start.val R.start.property A.driver (A.response A.coupledHistory)
    (B.response B.coupledHistory) A.driver_zero A.driver_trace hx hy
  intro t ht
  have htH : t ∈ Icc 0 (H : ℝ) := ⟨ht.1, ht.2.trans c.2.2⟩
  have ha : R.state t = A.response A.coupledHistory ⟨t,htH⟩ := by
    rw [physicalGlobal_state_eq R H t htH]
    exact Set.IccExtend_val H.coe_nonneg _ ⟨t,htH⟩
  have hb : S.state t = B.response B.coupledHistory ⟨t,htH⟩ := by
    rw [physicalGlobal_state_eq S H t htH]
    exact Set.IccExtend_val H.coe_nonneg _ ⟨t,htH⟩
  rw [ha,hb]
  exact congrArg (fun f ↦ f (⟨t,ht⟩ : HorizonTime (c : ℝ))) hp

end
end MindFormal.AstraCarried
