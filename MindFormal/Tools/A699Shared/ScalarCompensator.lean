import MindFormal.Tools.A699Shared.GlobalScalar
import MindFormal.Tools.GroupsWorld.TimeVariation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-- The physical floor push recovered from the primitive scalar equation.
Only the auxiliary horizon extension is held constant. -/
def scalarCompensator (H : ℝ≥0) (ν T x₀ : ℝ) (X W : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  X (min t H) - x₀ - timePrimitive H (fun s ↦ ν * (T - X s)) t -
    (W (min t H) - W 0)

theorem scalarDrift_integrable (H : ℝ≥0) (ν T : ℝ) (X : ℝ≥0 → ℝ)
    (hX : Continuous X) : IntegrableOn (fun s ↦ ν * (T - X s)) (Ioc 0 H) timeMeasure :=
  ((continuous_const.sub hX).const_mul ν).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem scalarCompensator_continuous (H : ℝ≥0) (ν T x₀ : ℝ) (X W : ℝ≥0 → ℝ)
    (hX : Continuous X) (hW : Continuous W) :
    Continuous (scalarCompensator H ν T x₀ X W) :=
  (((hX.comp (continuous_id.min continuous_const)).sub continuous_const).sub
    (timePrimitive_continuous H _ (scalarDrift_integrable H ν T X hX))).sub
      ((hW.comp (continuous_id.min continuous_const)).sub continuous_const)

/-- The recovered compensator is the actual minimal zero-floor regulator
of the scalar solver, including every initial and terminal endpoint. -/
theorem scalarCompensator_floor (H : ℝ≥0) (ν T x₀ : ℝ) (X W : ℝ≥0 → ℝ)
    (hX : Continuous X) (hW : Continuous W) (h0 : X 0 = x₀)
    (hx : ScalarDynamics H.coe_nonneg (restrictScalar H X hX) (restrictScalar H W hW)
      (fun s ↦ ν * (T - X s.toNNReal))) :
    scalarCompensator H ν T x₀ X W 0 = 0 ∧
      MonotoneOn (scalarCompensator H ν T x₀ X W) (Icc 0 H) ∧
      ∀ a b : ℝ≥0, a ≤ b → b ≤ H → (∀ s ∈ Icc a b, 0 < X s) →
        scalarCompensator H ν T x₀ X W a = scalarCompensator H ν T x₀ X W b := by
  obtain ⟨k,hk0,hkm,hkf,hke⟩ := hx.regulator
  have he (t : ℝ≥0) (ht : t ≤ H) :
      scalarCompensator H ν T x₀ X W t = k ⟨t,t.coe_nonneg,ht⟩ := by
    have h := hke ⟨t,t.coe_nonneg,ht⟩
    simp only [restrictScalar,ContinuousMap.coe_mk,Real.toNNReal_coe,
      Real.toNNReal_zero,h0] at h
    rw [scalarCompensator,min_eq_left ht,timePrimitive_eq_interval H _ ht]
    linarith
  refine ⟨?_,?_,?_⟩
  · rw [he 0 bot_le]
    exact hk0
  · intro a ha b hb hab
    rw [he a ha.2,he b hb.2]
    exact hkm hab
  · intro a b hab hb hp
    rw [he a (hab.trans hb),he b hb]
    apply hkf _ _ hab
    intro t ht
    change 0 < X t.val.toNNReal
    apply hp
    constructor
    · apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal _ t.property.1] using (show (a : ℝ) ≤ t from ht.1)
    · apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal _ t.property.1] using (show (t : ℝ) ≤ b from ht.2)

end
end MindFormal.A699Shared
