import MindFormal.Tools.CalibrationTransfer.LinearTube

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory CalibrationTransfer

def prefixTime {S H:ℝ} (hSH:S ≤ H) : C(HorizonTime S,HorizonTime H) :=
  ⟨fun t ↦ ⟨t,t.property.1,t.property.2.trans hSH⟩,by fun_prop⟩

def prefixMap {S H:ℝ} (hSH:S ≤ H) (x:C(HorizonTime H,ℝ)) : C(HorizonTime S,ℝ) :=
  x.comp (prefixTime hSH)

def free_prefix {S H:ℝ} (hS:0 ≤ S) (hSH:S ≤ H)
    {x ξ:C(HorizonTime H,ℝ)} {f:ℝ→ℝ}
    (D:NormalDynamics (hS.trans hSH) none none x ξ f) :
    NormalDynamics hS none none (prefixMap hSH x) (prefixMap hSH ξ) f where
  lower:=0
  upper:=0
  lower_mono:=fun _ _ _ ↦ le_rfl
  upper_mono:=fun _ _ _ ↦ le_rfl
  lower_bound:=by intros;contradiction
  upper_bound:=by intros;contradiction
  lower_absent:=fun _ ↦ rfl
  upper_absent:=fun _ ↦ rfl
  lower_flat:=by intros;contradiction
  upper_flat:=by intros;contradiction
  integrable:=D.integrable.mono_set (by
    rw [uIcc_of_le hS,uIcc_of_le (hS.trans hSH)]
    exact Icc_subset_Icc le_rfl hSH)
  equation:=by
    intro t
    have he:=D.equation (prefixTime hSH t)
    rw [D.lower_absent rfl,D.upper_absent rfl] at he
    simpa only [prefixMap,prefixTime,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,ContinuousMap.zero_apply,sub_self,add_zero] using he

end
end MindFormal.A640SharedReports
