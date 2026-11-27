import MindFormal.Chapters.Ch19.PracticeAndPerspective
import MindFormal.Chapters.ReferenceDoseData
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal
noncomputable section
open Set
open scoped BigOperators

/-- 23.16's beta limit uses actual admitted data, rather than a naked
exponential. For every finite physical horizon and fraction, arbitrarily
small positive admitted beta leaves more than that fraction in the matched
homogeneous reference at a strictly positive receiving state. The complete
native forcing and innovations remain separately charged by phase_error. -/
theorem separatingPractice_binding_limit (H z : ℝ) (hH : 0 ≤ H)
    (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ radius : ℝ, 0 < radius → ∃ beta : ℚ, ∃ hb : (practiceDoseData beta).Admissible,
      0 < beta ∧ beta < 1 ∧ (beta : ℝ) < radius ∧
      InstanceAdmission ((practiceDoseData beta).toInstance hb 1) ∧
      PhysicalMindState (practiceDoseState (1/4)) ∧
      z < Real.exp (-(rowGain ((practiceDoseData beta).toInstance hb 1).drift
        (fun _ ↦ 1) (practiceDoseState (1/4)) *
          (((practiceDoseData beta).toInstance hb 1).drift.β*
            mindActivity (practiceDoseState (1/4)) 0))*H) := by
  intro radius hr
  obtain ⟨small,hs,hsr,hs1,hex⟩ :=
    separatingPractice_no_uniform_physical_time H z (1/2) hH hz0 hz1 (by norm_num) radius hr
  obtain ⟨beta,hb0,hbs⟩ := exists_rat_btwn hs
  have hb0q : (0 : ℚ) < beta := by exact_mod_cast hb0
  have hb1q : beta < 1 := by exact_mod_cast hbs.trans hs1
  let hb := practiceDoseData_admissible hb0q hb1q
  refine ⟨beta,hb,hb0q,hb1q,hbs.trans hsr,
    (practiceDoseData beta).admission hb one_pos,practiceDoseState_physical (by norm_num),?_⟩
  rw [practiceDose_loss hb0q hb1q (by norm_num)]
  apply hex.trans_le
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The receiving-activity limit keeps beta strictly inside its admitted
range. Every state in the family has positive activity and live value,
presence, delivery, gain and both native writers. Only the homogeneous
reference factor is tested; no actual trajectory is held constant. -/
theorem separatingPractice_receiver_limit (H z : ℝ) (hH : 0 ≤ H)
    (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ radius : ℝ, 0 < radius → ∃ a : ℝ,
      let hb := practiceDoseData_admissible (beta := 1/2) (by norm_num) (by norm_num)
      let M := (practiceDoseData (1/2)).toInstance hb 1
      0 < a ∧ a < radius ∧ a < 1/2 ∧ InstanceAdmission M ∧
      PhysicalMindState (practiceDoseState a) ∧
      z < Real.exp (-(rowGain M.drift (fun _ ↦ 1) (practiceDoseState a)*
        (M.drift.β*mindActivity (practiceDoseState a) 0))*H) := by
  intro radius hr
  obtain ⟨a,ha,har,ha1,hex⟩ := separatingPractice_no_uniform_physical_time
    H z 1 hH hz0 hz1 (by norm_num) (min radius (1/2)) (lt_min hr (by norm_num))
  refine ⟨a,ha,har.trans_le (min_le_left _ _),har.trans_le (min_le_right _ _),
    (practiceDoseData (1/2)).admission _ one_pos,practiceDoseState_physical ha.le,?_⟩
  rw [practiceDose_loss (by norm_num) (by norm_num)
    (har.trans_le (min_le_right _ _)).le]
  norm_num at *
  exact hex

end
end MindFormal
