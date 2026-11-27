import MindFormal.Tools.CalibrationTransfer.Transfer
import MindFormal.Tools.A641Awareness.ScalarEnclosure
import MindFormal.Tools.CarrierReads

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def pool {C:Type*} [Fintype C] (σ:ℝ) (z:C→ℝ) : ℝ := σ+∑ i,z i

def normalizedTarget {C:Type*} [Fintype C] (σ g:ℝ) (z:C→ℝ) (i:C) : ℝ :=
  max (z i/pool σ z-g) 0

def targetLo {C:Type*} [Fintype C] (σ g:ℝ) (lo hi:C→ℝ) (i:C) : ℝ :=
  max (lo i/(σ+lo i+∑ j∈Finset.univ.erase i,hi j)-g) 0
def targetHi {C:Type*} [Fintype C] (σ g:ℝ) (lo hi:C→ℝ) (i:C) : ℝ :=
  max (hi i/(σ+hi i+∑ j∈Finset.univ.erase i,lo j)-g) 0

theorem share_mono {a a' b b':ℝ} (ha:0≤a) (haa:a≤a') (hb:0<b') (hbb:b'≤b) :
    a/(a+b)≤a'/(a'+b') := by
  have hp:0<a+b:=add_pos_of_nonneg_of_pos ha (hb.trans_le hbb)
  have hp':0<a'+b':=add_pos_of_nonneg_of_pos (ha.trans haa) hb
  rw [div_le_div_iff₀ hp hp']
  nlinarith [mul_le_mul haa hbb hb.le (ha.trans haa)]

theorem target_rectangle {C:Type*} [Fintype C] (z lo hi:C→ℝ) {σ g:ℝ}
    (hσ:0<σ) (hlo:∀ i,0≤lo i) (hz:∀ i,lo i≤z i ∧ z i≤hi i) (i:C) :
    targetLo σ g lo hi i≤normalizedTarget σ g z i ∧
      normalizedTarget σ g z i≤targetHi σ g lo hi i := by
  have hs:0≤∑ j∈Finset.univ.erase i,lo j:=Finset.sum_nonneg (fun j _ ↦ hlo j)
  have hl:(∑ j∈Finset.univ.erase i,lo j)≤∑ j∈Finset.univ.erase i,z j :=
    Finset.sum_le_sum (fun j _ ↦ (hz j).1)
  have hu:(∑ j∈Finset.univ.erase i,z j)≤∑ j∈Finset.univ.erase i,hi j :=
    Finset.sum_le_sum (fun j _ ↦ (hz j).2)
  have hp:pool σ z=z i+(σ+∑ j∈Finset.univ.erase i,z j) := by
    have hh:=Finset.sum_erase_add Finset.univ z (Finset.mem_univ i)
    unfold pool
    linarith
  have h1:=share_mono (hlo i) (hz i).1 (add_pos_of_pos_of_nonneg hσ (hs.trans hl))
    (add_le_add_right hu σ)
  have h2:=share_mono ((hlo i).trans (hz i).1) (hz i).2
    (add_pos_of_pos_of_nonneg hσ hs) (add_le_add_right hl σ)
  have rearr (a b:ℝ):σ+a+b=a+(σ+b):=by ring
  simp only [targetLo,targetHi,normalizedTarget,hp,rearr]
  exact ⟨max_le_max (sub_le_sub_right h1 g) le_rfl,
    max_le_max (sub_le_sub_right h2 g) le_rfl⟩

/-- A normal equation with the physical zero floor and no upper face is
exactly the scalar reflected equation; both original paths are unchanged. -/
theorem normal_scalar {H:ℝ} (hH:0≤H) (x w:C(HorizonTime H,ℝ)) (f:ℝ→ℝ)
    (D:CalibrationTransfer.NormalDynamics hH (some 0) none x w f) :
    ScalarDynamics hH x w f := by
  have hu:=D.upper_absent rfl
  have hk:D.lower ⟨0,le_rfl,hH⟩=0 := by
    have hh:=D.equation ⟨0,le_rfl,hH⟩
    simp only [intervalIntegral.integral_same,sub_self,add_zero,hu,ContinuousMap.zero_apply,sub_zero] at hh
    linarith
  refine ⟨D.integrable,⟨D.lower,hk,D.lower_mono,?_,?_⟩,D.lower_bound 0 rfl⟩
  · exact D.lower_flat 0 rfl
  · intro t
    simpa only [hu,ContinuousMap.zero_apply,sub_zero] using D.equation t

theorem floor_positive {σ own rivals theta:ℝ} (hσ:0<σ) (ho:0 ≤ own)
    (hr:0 ≤ rivals) (ht:0<theta)
    (hfloor:σ<own*(1-theta)/theta-rivals) : theta<own/(σ+own+rivals) := by
  have hp:0<σ+own+rivals:=by linarith
  rw [lt_div_iff₀ hp]
  have hh:σ+rivals<own*(1-theta)/theta:=by linarith
  have hi:=(lt_div_iff₀ ht).mp hh
  nlinarith only [hi]

theorem floor_negative {σ own rivals theta:ℝ} (hσ:0<σ) (ho:0 ≤ own)
    (hr:0 ≤ rivals) (ht:0<theta)
    (hfloor:own*(1-theta)/theta-rivals<σ) : own/(σ+own+rivals)<theta := by
  have hp:0<σ+own+rivals:=by linarith
  rw [div_lt_iff₀ hp]
  have hh:own*(1-theta)/theta<σ+rivals:=by linarith
  have hi:=(div_lt_iff₀ ht).mp hh
  nlinarith only [hi]

theorem expConv_constant {ν:ℝ} (hν:0<ν) (x0 target t:ℝ) :
    expConv ν x0 (fun _ ↦ target) t=
      Real.exp (-ν*t)*x0+(1-Real.exp (-ν*t))*target := by
  rw [expConv_eq,intervalIntegral.integral_mul_const,← mul_assoc,expKernel_integral hν]

end
end MindFormal.A640SharedReports
