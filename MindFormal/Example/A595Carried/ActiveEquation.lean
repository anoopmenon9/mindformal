import MindFormal.Example.A595Carried.ActiveField
import MindFormal.Run.A595Carried.FullReference
import MindFormal.Run.ReferenceEnclosure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem rate_eq (ε ω : ℝ) (l : Unit) : (mind ε ω).drift.rate l=1 := by
  norm_num [mind,Source.withDrive,Source.withGain,Source.withAttention,data,
    Nonidentification.data,RationalMind.toInstance,EquationInstance.drift]
theorem horizon_eq (ε ω : ℝ) (l : Unit) : (mind ε ω).drift.τ l=1 := by
  norm_num [mind,Source.withDrive,Source.withGain,Source.withAttention,data,
    Nonidentification.data,RationalMind.toInstance,EquationInstance.drift]
theorem activity_eq (ε ω : ℝ) :
    (mind ε ω).drift.activity.ν=1 ∧ (mind ε ω).drift.activity.σ=1 ∧
      (mind ε ω).drift.activity.g=1/10 ∧ (mind ε ω).drift.β=1/2 := by
  norm_num [mind,Source.withDrive,Source.withGain,Source.withAttention,data,
    Nonidentification.data,RationalMind.toInstance,EquationInstance.drift]
theorem residue_eq (ε ω : ℝ) (r : Unit → ℝ) : (mind ε ω).drift.residue r=0 := by
  norm_num [mind,Source.withDrive,Source.withGain,Source.withAttention,data,
    Nonidentification.data,RationalMind.toInstance,EquationInstance.drift,linearForm_apply]
theorem transform_eq (ε ω z : ℝ) : (mind ε ω).drift.transform.ψ z=max z 0 := rfl
theorem eta_eq (ε ω : ℝ) (b : Fin 2) : (mind ε ω).drift.η b=if b=0 then 1 else 2 := by
  fin_cases b <;> norm_num [mind,Source.withDrive,Source.withGain,Source.withAttention,data,
    Nonidentification.data,RationalMind.toInstance,EquationInstance.drift]
theorem response_eq (ε ω : ℝ) (z : Fin 2 → ℝ) (b : Fin 2) :
    (mind ε ω).drift.response z b=z b := by
  fin_cases b <;> norm_num [mind,Source.withDrive,Source.withGain,Source.withAttention,data,
    Nonidentification.data,RationalMind.toInstance,EquationInstance.drift,Fin.sum_univ_succ]

theorem presence_eq (ε ω : ℝ) (r : Unit → ℝ) : (mind ε ω).drift.presence r=r () := by
  norm_num [mind,Source.withDrive,Source.withGain,Source.withAttention,data,
    Nonidentification.data,RationalMind.toInstance,EquationInstance.drift,linearForm_apply]

theorem presence_derivative_eq (ε ω : ℝ) (r : Unit → ℝ) (hr : 0≤r) :
    (mind ε ω).drift.presenceDerivative r ()=1 := by
  change (data.drift data_admissible).presenceDerivative r ()=1
  rw [data.presenceDerivative_eq data_admissible r hr]
  norm_num [data,Nonidentification.data]

theorem drive_eq (ε ω : ℝ) (s : State) (i : Fin 3) :
    (mind ε ω).drift.drive (before i) (focus i) (mindValue s i)=driveAt i s := by
  fin_cases i <;> norm_num [mind,Source.withDrive,Source.withGain,Source.withAttention,data,
    Nonidentification.data,RationalMind.toInstance,EquationInstance.drift,Source.drive,
    driveAt,before,focus]

theorem residual_eq (ε ω : ℝ) (s : State) (hs : PhysicalMindState s) (b : Fin 2) :
    assembledResidual (mind ε ω).drift before s () b=surpriseAt b s := by
  have hr (j : Fin 3) : assembledPresenceRate (mind ε ω).drift s j=
      mindActivity s j-mindTrace s j () := by
    simp only [assembledPresenceRate,Fintype.sum_unique,presence_derivative_eq ε ω _ (hs.2 j)]
    rw [rate_eq]
    simp
  change (mind ε ω).delivery (fun i ↦ before i.val) b+
    ∑ j,(assembledPresenceRate (mind ε ω).drift s j-
      (mind ε ω).drift.presence (mindTrace s j)/(mind ε ω).drift.τ ())*mindValue s j b ()=_
  rw [delivery_eq]
  simp only [hr,presence_eq,horizon_eq,div_one]
  unfold surpriseAt
  congr 1
  · fin_cases b <;> norm_num [before]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The bounded field is the original complete drift, including the
derivative of c in III and both structural writers. -/
theorem field_eq (ε ω : ℝ) (s : State) (hs : PhysicalMindState s) :
    assembledDrift (mind ε ω).drift before focus s=field s := by
  have hi : assembledInputs (mind ε ω).drift before focus s=
      fun i ↦ max (driveAt i s+predictAt i s) 0 := by
    funext i
    simp only [assembledInputs,drive_eq,rawInput]
    rw [transform_eq,residue_eq]
    simp only [add_zero,predictAt]
  have hg : (mind ε ω).drift.gain (fun a b ↦ |assembledResidual (mind ε ω).drift before s a b|)=gainAt s := by
    change 0+1*(1+Saturation.ratio
      (|assembledResidual (mind ε ω).drift before s () 0|+|assembledResidual (mind ε ω).drift before s () 1|))=_
    rw [residual_eq ε ω s hs,residual_eq ε ω s hs]
    simp only [zero_add,one_mul,gainAt]
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,t⟩ | ⟨i,l⟩))
  · dsimp only [assembledDrift,Sum.elim_inl]
    rw [(activity_eq ε ω).2.2.2]
    rw [presence_eq,drive_eq,hg]
    dsimp only [field,bracketAt,predictAt]
    ring
  · dsimp only [assembledDrift,Sum.elim_inr,Sum.elim_inl]
    rw [(activity_eq ε ω).1,(activity_eq ε ω).2.1,(activity_eq ε ω).2.2.1]
    rw [hi]
    exact one_mul _
  · cases t
    dsimp only [assembledDrift,Sum.elim_inr,Sum.elim_inl]
    rw [presence_eq,eta_eq,response_eq,residual_eq ε ω s hs]
    rfl
  · cases l
    dsimp only [assembledDrift,Sum.elim_inr]
    rw [rate_eq]
    exact one_mul _

theorem initial_in_box : initial.val∈box := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [initial,mindActivity]
  · intro i
    fin_cases i <;> norm_num [initial,mindTrace]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [initial,mindRelation]
  · intro i b
    fin_cases i <;> fin_cases b <;> norm_num [initial,mindValue]

theorem box_physical {s : State} (hs : s∈box) : PhysicalMindState s :=
  ⟨fun i ↦ (hs.1 i).1,fun i l ↦ by cases l; exact (hs.2.1 i).1⟩

theorem slope_initial : scoreSlope initial.val=gamma := by
  have he := field_eq 1 0 initial.val initial.property
  have h := initial_score_slope 1 0
  rw [he] at h
  change targetAt 1 initial.val-mindActivity initial.val 1+
    2*(mindTrace initial.val 1 ()*1*surpriseAt 0 initial.val)-
      mindTrace initial.val 1 ()*2*surpriseAt 1 initial.val=gamma at h
  dsimp only [scoreSlope]
  linarith

end
end MindFormal.A595Carried.Active
