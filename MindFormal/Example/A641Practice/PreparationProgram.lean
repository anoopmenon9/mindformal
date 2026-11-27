import MindFormal.Example.A641Practice.PreparationPrimitives
import MindFormal.Example.TaskPreparations.Returns
import MindFormal.Run.RetellingSeparation.NativeRelease
import MindFormal.Run.A595Carried.Episodes

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def favored (b : Bool) : Fin 6 := if b then 0 else 1

def initial (b : Bool) : PhysicalState 6 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inl i) => if i=0 ∨ i=1 then 1/2 else 0
    | .inr (.inr (.inl (i,k,_))) => if i=favored b then (if k=0 then 1 else 0)
        else if i=favored (!b) then (if k=1 then 1 else 0) else 0
    | .inr (.inr (.inr _)) => 0,
    by constructor <;> intro i <;> (try intro l) <;> fin_cases i <;>
      norm_num [mindActivity,mindTrace]⟩

/-- Each actual act returns both primary kinds after .2, for .1.
The latest slot suffices because the native action pause is one. -/
def pulseLabel (t : ℝ) (h : FiniteActionHistory (Fin 6)) : Fin 6 ⊕ Unit :=
  if RetainedClock.nextIndex h≠0 ∧ (TaskPreparations.lastSlot h).1+1/5 ≤ t ∧
      t < (TaskPreparations.lastSlot h).1+3/10 then (TaskPreparations.lastSlot h).2
  else Sum.inr ()

theorem pulseLabel_measurable :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 6) ↦ pulseLabel p.1 p.2) := by
  have hl : Measurable (fun p : ℝ × FiniteActionHistory (Fin 6) ↦ TaskPreparations.lastSlot p.2) :=
    TaskPreparations.lastSlot_measurable.comp measurable_snd
  apply Measurable.ite _ hl.snd measurable_const
  exact (measurableSet_eq_fun (RetainedClock.nextIndex_measurable.comp measurable_snd)
    (measurable_const (a := 0))).compl.inter
      ((measurableSet_le (hl.fst.add_const (1/5)) measurable_fst).inter
        (measurableSet_lt measurable_fst (hl.fst.add_const (3/10))))

def primary (cost : ℝ) (label : Fin 6 ⊕ Unit) : Fin 6 → ℝ :=
  match label with
  | .inr _ => 0
  | .inl j => if j=0 then ![0,0,0,0,1/5-cost/10,1/5]
      else if j=1 then ![0,0,0,0,1/5,1/10] else ![0,0,0,0,1/10,1/10]

def diagnostic (probe changed : Bool) (t : ℝ) (h : FiniteActionHistory (Fin 6)) : Fin 6 → ℝ :=
  if changed ∧ 1 ≤ t ∧ t ≤ 3/2 then
    ![0,0,10,if (h.val 0).2=Sum.inl (favored probe) then 10 else 0,0,0]
  else 0

def returned (cost : ℝ) (probe changed : Bool) (p : ℝ × FiniteActionHistory (Fin 6)) : Fin 6 → ℝ :=
  primary cost (pulseLabel p.1 p.2)+diagnostic probe changed p.1 p.2

theorem returned_measurable (cost : ℝ) (probe changed : Bool) : Measurable (returned cost probe changed) := by
  have hp : Measurable (fun p : ℝ × FiniteActionHistory (Fin 6) ↦ primary cost (pulseLabel p.1 p.2)) :=
    (measurable_of_finite (primary cost)).comp pulseLabel_measurable
  apply hp.add
  unfold diagnostic
  have htime : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 6) | changed ∧ 1 ≤ p.1 ∧ p.1 ≤ 3/2} := by
    cases changed
    · simp
    · have hf : Measurable (fun p : ℝ × FiniteActionHistory (Fin 6) ↦ p.1) := measurable_fst
      convert (measurableSet_le (measurable_const (a := (1:ℝ))) hf).inter
        (measurableSet_le hf (measurable_const (a := (3/2:ℝ)))) using 1
      ext p
      simp
  apply Measurable.ite htime
  · apply Measurable.of_eval
    intro i
    fin_cases i <;> first
    | exact measurable_const
    | exact Measurable.ite
        (measurableSet_eq_fun
          (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_snd)).snd)
          measurable_const) measurable_const measurable_const
  · exact measurable_const

theorem returned_bounds {cost : ℝ} (hc : cost∈Icc (0:ℝ) 1) (probe changed : Bool)
    (p : ℝ × FiniteActionHistory (Fin 6)) (i : Fin 6) :
    returned cost probe changed p i∈Icc (0:ℝ) 10 := by
  change primary cost (pulseLabel p.1 p.2) i+diagnostic probe changed p.1 p.2 i∈_
  cases hl : pulseLabel p.1 p.2 with
  | inr _ => fin_cases i <;> dsimp [primary,diagnostic] <;> split_ifs <;> norm_num
  | inl j => fin_cases i <;> dsimp [primary,diagnostic] <;> split_ifs <;>
      norm_num at * <;> constructor <;> linarith [hc.1,hc.2]

def program (cost : ℝ) (hc : cost∈Icc (0:ℝ) 1) (probe changed : Bool) : A595Carried.InputProgram 6 where
  read := returned cost probe changed
  measurable := returned_measurable cost probe changed
  bound := 10
  bound_nonneg := by norm_num
  bounded := fun p ↦ (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 10)).mpr fun i ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (returned_bounds hc probe changed p i).1]
    exact (returned_bounds hc probe changed p i).2
  nonnegative := fun p i ↦ (returned_bounds hc probe changed p i).1

theorem amplitude_eq (ε noise : ℝ) (z : InstanceArguments 6 2 Unit Unit) :
    (mind ε noise).amplitude z=PageFamily.matrix noise := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    simp only [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,scaledPresence,pageDrive,data,RationalMind.toInstance,PageFamily.matrix]
  all_goals first | (split_ifs <;> norm_num) | norm_num

def constantNoise (ε noise : ℝ) : ConstantInstanceNoise (mind ε noise) := ⟨_,amplitude_eq ε noise⟩
def horizon : ℝ≥0 := 3/2

def experiment {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (ε noise : ℝ) (he : 0 < ε) (hn : 0 < noise)
    (cost : ℝ) (hc : cost∈Icc (0:ℝ) 1) (prep probe changed : Bool) :
    StateExperiment Ω 6 2 Unit Unit Coord :=
  A595Carried.episodeExperiment (mind ε noise) (admitted he hn) B hB (program cost hc probe changed)
    (fun _ i hi ↦ by change i∉data.sensed at hi;simp [data] at hi)
    (initial prep) ⟨0,0,0,horizon⟩ (fun _ ↦ noise) (fun _ ↦ hn) (by
      intro z hz c
      rw [amplitude_eq]
      rcases c with c | (c | (c | c)) <;> simp [PageFamily.matrix,sq_nonneg])

end
end MindFormal.A641Practice.Preparation
