import MindFormal.Example.A695LogicPaper.TC7ReadControls

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set

/-- The arms share their instruction, cue and calibrated read from
time one. The continue arm alone keeps zero input during examination. -/
def protocolInput (continued : Bool) (Q4 Q2 ε ν p t : ℝ) (i : Fin 6) : ℝ :=
  if t ≤ 0 ∨ (continued=true ∧ t ≤ 1) then 0
  else if t ≤ 11/10 then (if i=4 then Q4 else 0)
  else if t ≤ p then (if i=2 then Q2 else 0)
  else calibratedRead ε ν p t i

theorem protocol_measurable (continued : Bool) (Q4 Q2 ε ν p : ℝ) :
    Measurable (protocolInput continued Q4 Q2 ε ν p) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold protocolInput
  apply Measurable.ite
  · exact measurableSet_Iic.union ((by measurability : MeasurableSet
      {t : ℝ | continued=true}).inter measurableSet_Iic)
  · exact measurable_const
  · apply Measurable.ite measurableSet_Iic measurable_const
    apply Measurable.ite measurableSet_Iic measurable_const
    exact (measurable_pi_apply i).comp (calibrated_read_continuous ε ν p).measurable

theorem protocol_nonnegative (continued : Bool) {Q4 Q2 : ℝ}
    (h4 : 0 ≤ Q4) (h2 : 0 ≤ Q2) (ε ν p t : ℝ) :
    0 ≤ protocolInput continued Q4 Q2 ε ν p t := by
  intro i
  unfold protocolInput
  split_ifs <;> first | exact le_rfl | exact h4 | exact h2 |
    exact calibrated_read_nonnegative ε ν p t i

theorem protocol_bound (continued : Bool) {Q4 Q2 ε ν : ℝ}
    (h4 : 0 ≤ Q4) (h2 : 0 ≤ Q2) (hε : ε∈Ioc (0 : ℝ) (1/100))
    (hν : 0 ≤ ν) (p t : ℝ) :
    ‖protocolInput continued Q4 Q2 ε ν p t‖ ≤ Q4+Q2+9/ε+24 := by
  have hB : 0 ≤ Q4+Q2+9/ε+24 := by positivity [hε.1]
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (protocol_nonnegative continued h4 h2 ε ν p t i)]
  unfold protocolInput
  split_ifs
  · exact hB
  · linarith [div_pos (by norm_num : (0 : ℝ)<9) hε.1]
  · exact hB
  · linarith [div_pos (by norm_num : (0 : ℝ)<9) hε.1]
  · exact hB
  · have h := (calibrated_read_bounds hε hν p t i).1
    linarith

theorem protocol_examination (Q4 Q2 ε ν p : ℝ) {t : ℝ}
    (ht : t∈Icc (0 : ℝ) 1) : protocolInput true Q4 Q2 ε ν p t=0 := by
  funext i
  simp [protocolInput,ht.2]

theorem protocol_quiet_response (continued : Bool) (Q4 Q2 ε ν : ℝ)
    {p t : ℝ} (ht : t ≤ p) (i : Fin 6) (hi : i.val<2) :
    protocolInput continued Q4 Q2 ε ν p t i=0 := by
  have hi4 : i≠4 := by intro he; subst i; norm_num at hi
  have hi2 : i≠2 := by intro he; subst i; norm_num at hi
  simp only [protocolInput]
  split_ifs <;> simp_all

theorem protocol_read (continued : Bool) (Q4 Q2 ε ν : ℝ)
    {p t : ℝ} (hp : 11/10 ≤ p) (ht : p<t) :
    protocolInput continued Q4 Q2 ε ν p t=calibratedRead ε ν p t := by
  funext i
  have ht0 : ¬t ≤ 0 := by linarith
  have ht1 : ¬t ≤ 1 := by linarith
  have ht4 : ¬t ≤ 11/10 := by linarith
  simp [protocolInput,ht0,ht1,ht4,not_le.mpr ht]

theorem protocol_primary_zero (continued : Bool) (Q4 Q2 ε ν p t : ℝ) :
    protocolInput continued Q4 Q2 ε ν p t 5=0 := by
  simp [protocolInput,calibratedRead]

end
end MindFormal.A695LogicPaper.TC7
