import MindFormal.Tools.A695LearningValue.StartOU
import MindFormal.Tools.A695LearningValue.RecallForcing
import MindFormal.Tools.A641Awareness.ScalarSupport

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set ReflectedOU A641Awareness
open scoped NNReal

def nnTime (H : ℝ≥0) : C(Icc (0 : ℝ≥0) H, HorizonTime (H : ℝ)) :=
  ⟨fun t ↦ ⟨t,NNReal.coe_nonneg _,t.property.2⟩,by fun_prop⟩

/-- A primitive source control realizes any nonnegative continuous probe
curve while retaining the accumulated recall forcing in the equation. -/
def recallControl (H : ℝ≥0) (γ K : ℝ) (x : C(HorizonTime (H : ℝ), ℝ)) :
    C(Icc (0 : ℝ≥0) H, ℝ) :=
  (γ⁻¹) • (curveDriver H.coe_nonneg 1 x-K • recallForcing (H : ℝ)).comp (nnTime H)

theorem recallControl_zero (H : ℝ≥0) (γ K : ℝ)
    (x : C(HorizonTime (H : ℝ), ℝ)) :
    recallControl H γ K x ⟨0,bot_le,bot_le⟩=0 := by
  change γ⁻¹*(curveControl H.coe_nonneg 1 x 0-K*recallForcing (H : ℝ)
    ⟨0,le_rfl,H.coe_nonneg⟩)=0
  rw [curveControl_zero,recallForcing_zero H.coe_nonneg]
  ring

theorem recallControl_path (H : ℝ≥0) {γ : ℝ} (hγ : γ ≠ 0) (K : ℝ)
    (x : C(HorizonTime (H : ℝ), ℝ)) (hx : ∀ t, 0 ≤ x t) :
    centeredOU H (x ⟨0,le_rfl,H.coe_nonneg⟩) γ (K • recallForcing (H : ℝ))
      (recallControl H γ K x)=x := by
  let v := curveDriver H.coe_nonneg 1 x
  have hv0 : v ⟨0,le_rfl,H.coe_nonneg⟩=0 := curveControl_zero H.coe_nonneg 1 x
  have he : γ • (centerPath H (recallControl H γ K x)).comp (realTime H)+
      K • recallForcing (H : ℝ)=v := by
    ext t
    change γ*(recallControl H γ K x (realTime H t)-
      recallControl H γ K x ⟨0,bot_le,bot_le⟩)+K*recallForcing (H : ℝ) t=v t
    rw [recallControl_zero]
    change γ*(γ⁻¹*(v t-K*recallForcing (H : ℝ) t)-0)+K*recallForcing (H : ℝ) t=v t
    field_simp [hγ]
    ring
  have ho := start_scalarOU_eq_reflected_lift H.coe_nonneg (1 : ℝ≥0)
    (x ⟨0,le_rfl,H.coe_nonneg⟩) (hx _) v hv0
  simp only [NNReal.coe_one] at ho
  have hclose := scalar_curve_close H.coe_nonneg (1 : ℝ≥0) x v hx
    (δ := 0) le_rfl (by
      intro t
      change |curveControl H.coe_nonneg 1 x t-curveControl H.coe_nonneg 1 x 0-
        curveControl H.coe_nonneg 1 x t| ≤ 0
      rw [curveControl_zero]
      simp)
  unfold centeredOU ouPath ouInput
  rw [he]
  apply ho.symm.trans
  ext t
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [mul_zero] using hclose t))

end
end MindFormal.A695LearningValue
