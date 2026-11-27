import MindFormal.Example.A595Carried.Nonidentification

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false

namespace MindFormal.A595Carried.Nonidentification
noncomputable section
open Set
open scoped NNReal BigOperators

theorem delivery_eq (ε : ℝ) (u : Fin 3 → ℝ) (b : Fin 2) :
    (mind ε).delivery (fun i ↦ u i.val) b=if b=0 then u 1 else u 2 := by
  change (∑ i : {i : Fin 3 // i∈data.primary},(data.delivery b i.val:ℝ)*u i.val)=_
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
    (fun i ↦ (data.delivery b i:ℝ)*u i)]
  fin_cases b <;> norm_num [data]

theorem matching_coordinates :
    (∀ i j,mindRelation (initial true).val i j=mindRelation (initial false).val i j) ∧
    (∀ i,mindActivity (initial true).val i=mindActivity (initial false).val i) ∧
    (∀ i l,mindTrace (initial true).val i l=mindTrace (initial false).val i l) ∧
    (∀ i b t,i≠0 → mindValue (initial true).val i b t=mindValue (initial false).val i b t) ∧
    mindValue (initial true).val 0 0 ()=1 ∧ mindValue (initial false).val 0 0 ()=0 ∧
    mindValue (initial true).val 0 1 ()=mindValue (initial false).val 0 1 () := by
  refine ⟨fun _ _ ↦ rfl,fun _ ↦ rfl,fun _ _ ↦ rfl,?_,rfl,rfl,rfl⟩
  intro i b t hi
  simp [initial,mindValue,hi]

theorem surprise (ε : ℝ) :
    assembledResidual (mind ε).drift ![1/5,2/5,3/10] (initial true).val ()=![1/5,1/10] ∧
    assembledResidual (mind ε).drift ![1/5,2/5,3/10] (initial false).val ()=![2/5,1/10] := by
  constructor <;> funext b <;> fin_cases b <;>
    norm_num [assembledResidual,assembledPresenceRate,mind,Source.withDrive,Source.withGain,
      data,RationalMind.toInstance,EquationInstance.drift,initial,mindActivity,mindValue,mindTrace,
      Fin.sum_univ_succ]
  all_goals rw [delivery_eq]
  all_goals norm_num

theorem moving_gain (ε : ℝ) : (mind ε).gain 0<(mind ε).gain (fun _ _ ↦ 1) := by
  norm_num [mind,Source.withDrive,Source.withGain,PageFamily.gain,Saturation.ratio]

theorem unequal_rates (ε : ℝ) : (mind ε).η 0=1/10 ∧ (mind ε).η 1=1/5 := by
  norm_num [mind,Source.withDrive,Source.withGain,data,RationalMind.toInstance]

end
end MindFormal.A595Carried.Nonidentification
