import MindFormal.Example.A630GameLearning.Certification
import MindFormal.Tools.A630GameLearning.RecordLearning

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev JointMarks := Fin 2→ActionSlot (Fin 4)
abbrev NextRecord := JointMarks×(Fin 2→ℝ)

def pairComplete (h : JointMarks) : Prop :=
  ∀ a,(h a).1∈Icc (0:ℝ) 1 ∧ (h a).2≠Sum.inr ()

theorem pairComplete_measurable : MeasurableSet {h : JointMarks | pairComplete h} := by
  simp only [pairComplete,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro a
  exact ((measurable_pi_apply a).fst measurableSet_Icc).inter
    ((measurableSet_eq_fun (measurable_pi_apply a).snd
      (measurable_const (a:=(Sum.inr () : Fin 4⊕Unit)))).compl)

def pairPayoff (h : JointMarks) (a : Fin 2) : ℝ :=
  if pairComplete h then Game.benefit (h a).2 (h (Game.other a)).2-1/8 else 0

def deviationGain (h : JointMarks) (a : Fin 2) : ℝ :=
  if pairComplete h then
    Game.benefit (.inl 0) (h (Game.other a)).2-Game.benefit (h a).2 (h (Game.other a)).2 else 0

theorem pairPayoff_measurable : Measurable (fun h : JointMarks ↦ pairPayoff h) := by
  apply Measurable.of_eval
  intro a
  exact Measurable.ite pairComplete_measurable
    (((measurable_of_countable (fun p : (Fin 4⊕Unit)×(Fin 4⊕Unit) ↦ Game.benefit p.1 p.2)).comp
      ((measurable_pi_apply a).snd.prodMk (measurable_pi_apply (Game.other a)).snd)).sub_const _) measurable_const

theorem deviationGain_measurable (a : Fin 2) : Measurable (fun h : JointMarks ↦ deviationGain h a) := by
  have hb : Measurable (fun h : JointMarks ↦ Game.benefit (h a).2 (h (Game.other a)).2) :=
    (measurable_of_countable (fun p : (Fin 4⊕Unit)×(Fin 4⊕Unit) ↦ Game.benefit p.1 p.2)).comp
      ((measurable_pi_apply a).snd.prodMk (measurable_pi_apply (Game.other a)).snd)
  have hc : Measurable (fun h : JointMarks ↦ Game.benefit (.inl 0) (h (Game.other a)).2) :=
    (measurable_of_countable (fun j : Fin 4⊕Unit ↦ Game.benefit (.inl 0) j)).comp
      (measurable_pi_apply (Game.other a)).snd
  exact Measurable.ite pairComplete_measurable (hc.sub hb) measurable_const

theorem deviationGain_bounds (h : JointMarks) (a : Fin 2) :
    deviationGain h a∈Icc (0:ℝ) 1 := by
  unfold deviationGain
  split_ifs with hc
  · cases hi : (h a).2 with
    | inr u => cases u;exact (hc a).2 hi |>.elim
    | inl i =>
      cases hj : (h (Game.other a)).2 with
      | inr u => cases u;exact (hc (Game.other a)).2 hj |>.elim
      | inl j =>
        change Game.stage 0 j-Game.stage i j∈Icc (0:ℝ) 1
        have h0 := Game.stage_bounds 0 j
        have hi' := Game.stage_bounds i j
        constructor
        · by_cases hz : i=0
          · subst i;linarith
          · have hd := Game.dominant j
            have he : Game.stage i j=Game.stage 1 j := by simp [Game.stage,hz]
            rw [he]
            linarith
        · linarith [h0.2,hi'.1]
  · norm_num

def canonicalNext (arm : Bool) : NextRecord :=
  (fun _ ↦ (1,Sum.inl (nextLabel arm)),fun _ ↦ if arm then 1/8 else 7/8)

theorem canonicalNext_ne : canonicalNext true≠canonicalNext false := by
  intro h
  have hh := congrArg (fun y : NextRecord ↦ (y.1 0).2) h
  norm_num [canonicalNext,nextLabel] at hh

theorem next_payoffs (arm : Bool) :
    pairPayoff (canonicalNext arm).1=(canonicalNext arm).2 := by
  funext a
  cases arm <;> norm_num [pairPayoff,pairComplete,canonicalNext,nextLabel,Game.benefit,Game.stage]

theorem reminder_gain (a : Fin 2) : deviationGain (canonicalNext true).1 a=1/4 := by
  norm_num [deviationGain,pairComplete,canonicalNext,nextLabel,Game.benefit,Game.stage]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/10000000)) (arm : Bool)
    {B : GroupSources→ℝ≥0→Ω→ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he.1 (armZ_bounds arm)) hB}
    (L : r.Regulator)

def nextRecord (ω : Ω) : NextRecord :=
  let h : JointMarks := fun a ↦ ((complete L).observed.records 1 ω a false).val.val 1
  (h,pairPayoff h)

theorem nextRecord_measurable : Measurable (nextRecord he arm L) := by
  have hr := ((complete L).observed.measurable_records 1).mono (ℱ.le 1) le_rfl
  have hh : Measurable (fun ω : Ω ↦ fun a ↦
      ((complete L).observed.records 1 ω a false).val.val 1) := by
    apply Measurable.of_eval
    intro a
    have hf : Measurable (fun h : GroupClockHistories (Fin 2) (fun _ ↦ 4) ↦
        (h a false).val.val 1) :=
      (measurable_pi_apply 1).comp (measurable_subtype_coe.comp
        (measurable_subtype_coe.comp ((measurable_pi_apply false).comp (measurable_pi_apply a))))
    exact hf.comp hr
  exact hh.prodMk (pairPayoff_measurable.comp hh)

def nextLaw : Measure NextRecord := μ.map (nextRecord he arm L)

instance nextLaw_probability : IsProbabilityMeasure (nextLaw he arm L) := by
  unfold nextLaw
  infer_instance

theorem certified_next {ω : Ω} (hc : Certified he arm L ω) :
    nextRecord he arm L ω=canonicalNext arm := by
  have hm : (fun a ↦ ((complete L).observed.records 1 ω a false).val.val 1)=
      (canonicalNext arm).1 := by
    funext a
    exact hc.2.1 a
  change (_,pairPayoff _)=_
  rw [hm,next_payoffs]

theorem next_probability : 1-Q epsilon≤(nextLaw he arm L).real {canonicalNext arm} := by
  obtain ⟨good,hgood,hprob,hcert⟩ := certified_probability he arm L
  have hs : good⊆(nextRecord he arm L) ⁻¹' {canonicalNext arm} :=
    fun ω hω ↦ certified_next he arm L (hcert ω hω)
  have hm := measureReal_mono (μ:=μ) hs
  unfold nextLaw
  rw [measureReal_def,Measure.map_apply (nextRecord_measurable he arm L) (measurableSet_singleton _)]
  exact hprob.trans hm

theorem expected_reminder_gain
    {rr : PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he.1 (armZ_bounds true)) hB}
    (LR : rr.Regulator) (a : Fin 2) :
    (1-Q epsilon)/4≤∫ y,deviationGain y.1 a ∂(nextLaw he true LR) := by
  have h := expectation_lower (nextLaw he true LR) (fun y : NextRecord ↦ deviationGain y.1 a)
    ((deviationGain_measurable a).comp measurable_fst)
    (fun y ↦ deviationGain_bounds y.1 a) {canonicalNext true} (measurableSet_singleton _)
    (c:=(1/4:ℝ)) (by intro y hy;rw [Set.mem_singleton_iff.mp hy,reminder_gain])
  have hp := next_probability he true LR
  linarith

end
end MindFormal.A630GameLearning.Source
