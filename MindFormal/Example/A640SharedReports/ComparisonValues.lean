import MindFormal.Example.A640SharedReports.TrainingBounds
import MindFormal.Tools.A617Judgment.SupportBlankWriterBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem comparison_presence_derivative (floor:Bool) (r:Unit→ℝ) (hr:0≤r):
    (comparisonData floor).presenceDerivative r ()=1:=by
  have hh:=(data floor false true).presenceDerivative_eq (data_admitted floor false true) r hr ()
  change ((data floor false true).drift (data_admitted floor false true)).presenceDerivative r ()=1
  simpa only [data,Rat.cast_one] using hh

theorem comparison_presence (floor:Bool) (r:Unit→ℝ):
    (comparisonData floor).presence r=r ():=by
  simp [comparisonData,data,RationalMind.drift,RationalMind.toInstance,EquationInstance.drift]

theorem comparison_eta (floor:Bool) (b:Fin 2):
    (comparisonData floor).η b=(if b=0 then 1 else 2):=by
  fin_cases b <;> norm_num [comparisonData,data,RationalMind.drift,RationalMind.toInstance,EquationInstance.drift]

theorem comparison_horizon (floor:Bool):(comparisonData floor).τ ()=1:=by
  norm_num [comparisonData,data,RationalMind.drift,RationalMind.toInstance,EquationInstance.drift]

theorem comparison_response (floor:Bool) (z:Fin 2→ℝ) (b:Fin 2):
    (comparisonData floor).response z b=z b:=by
  fin_cases b <;> simp [comparisonData,data,RationalMind.drift,RationalMind.toInstance,EquationInstance.drift,Fin.sum_univ_two]

theorem comparison_residual (floor:Bool) (u:Fin 3→ℝ) (z:State)
    (hz:PhysicalMindState z) (b:Fin 2):
    assembledResidual (comparisonData floor) u z () b=
      ∑ j,(1000000*mindActivity z j-1000001*mindTrace z j ())*mindValue z j b ():=by
  unfold assembledResidual
  have hrew:(comparisonData floor).reward u b=0:=rfl
  rw [hrew,zero_add]
  simp only [comparison_presence,comparison_horizon]
  apply Finset.sum_congr rfl
  intro j _
  unfold assembledPresenceRate
  rw [Fintype.sum_unique,comparison_presence_derivative floor _ (hz.2 j)]
  change (1*1000000*(mindActivity z j-mindTrace z j ())-mindTrace z j ()/1)*mindValue z j b ()=_
  ring

theorem comparison_value_row (floor:Bool) (u q:Fin 3→ℝ) (z:State)
    (hz:PhysicalMindState z) (i:Fin 3) (b:Fin 2):
    assembledDrift (comparisonData floor) u q z (.inr (.inr (.inl (i,b,()))))=
      valueWriter (if b=0 then 1 else 2) 1000000 1 0 (mindActivity z)
        (fun j ↦ mindTrace z j ()) (fun j b ↦ mindValue z j b ()) i b:=by
  simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,comparison_presence,comparison_eta,comparison_response]
  rw [comparison_residual floor u z hz]
  unfold valueWriter valueCoefficient
  simp only [Pi.zero_apply,mul_zero,zero_add,div_one]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)

theorem ref_trace_unit (hstart:R.start.val=0) {t:ℝ} (ht:t∈Icc (0:ℝ) H) (i:Fin 3):
    |refR R t i|≤1:=by
  rw [ref_trace R hstart i ht]
  have hc:=((continuous_apply i).comp (refX_continuous R))
  have hb:=expConv_bounds (by norm_num : (0:ℝ)<1000000) ht.1 (le_rfl : (0:ℝ)≤0)
    (hc.intervalIntegrable 0 t) (fun s _ ↦ ref_activity_nonnegative R s i)
    (fun s hs ↦ (le_abs_self _).trans (ref_activity_unit R hstart ⟨hs.1,hs.2.trans ht.2⟩ i))
  simp only [Function.comp_def] at hb
  rw [abs_of_nonneg hb.1]
  simpa only [max_eq_right (by norm_num : (0:ℝ)≤1)] using hb.2

end
end MindFormal.A640SharedReports.Source
