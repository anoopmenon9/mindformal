import MindFormal.Example.ReadWitness
import MindFormal.Run.GroupsWorld.FiniteAdmission
import MindFormal.Run.GroupsWorld.NativeTrade
import MindFormal.Tools.A640Standards.BinaryCoupling

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048

namespace MindFormal.A640Standards.PreparedRelease
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

def data : RationalMind 4 2 Unit Unit Unit :=
  { ReadWitness.data 1 (1/10) 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) true with
    outputValue := fun b _ ↦ if b=0 then 1 else -1
    actionBar := 0 }

theorem admissible : data.Admissible := by
  constructor <;> (try dsimp only [data, ReadWitness.data]) <;> decide +kernel

def mind (ε : ℝ) := data.toInstance admissible ε

def constantNoise (ε : ℝ) : ConstantInstanceNoise (mind ε) where
  matrix c j := ε * (data.loading c j : ℝ)
  constant _ := rfl

/-- Both output activities are two. Only the signed entering value
bank carries the random score offset; traces and all links start at zero. -/
def prepared (z : ℝ) : PhysicalState 4 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inl i) => if i.val<2 then 2 else 0
    | .inr (.inr (.inl (i,b,_))) =>
        if b=0 then if i=0 then z else if i=1 then -z else 0 else 0
    | _ => 0,
    by
      constructor
      · intro i; dsimp [mindActivity]; split_ifs <;> norm_num
      · intro i l; norm_num [mindTrace]⟩

theorem prepared_score (ε z : ℝ) (i : Fin 4) :
    (mind ε).reads.scores false (prepared z) i =
      if i=0 then 2+z else if i=1 then 2-z else 0 := by
  fin_cases i <;> norm_num [mind,RationalMind.toInstance,data,ReadWitness.data,
    PhysicalNativeReads.scores,physicalReadState,RationalMind.readMap,linearRead,
    prepared,mindActivity,mindValue,
    Fin.sum_univ_succ,sub_eq_add_neg]

theorem prepared_guard (ε z : ℝ) (i : Fin 4) :
    (mind ε).reads.guards false (prepared z) i =
      if i.val<2 then (mind ε).reads.scores false (prepared z) i else -1 := by
  fin_cases i <;> norm_num [mind,RationalMind.toInstance,data,ReadWitness.data,
    PhysicalNativeReads.guards,PhysicalNativeReads.scores,physicalReadState,RationalMind.readMap,
    prepared,
    mindActivity,mindValue,Fin.sum_univ_succ]

def winner (z : ℝ) : Fin 4 := if 0<z then 0 else 1

theorem prepared_wins (ε : ℝ) {z : ℝ} (hz : |z| < 1) (hne : z ≠ 0) :
    0 ≤ (mind ε).reads.guards false (prepared z) (winner z) ∧
    ∀ i, i≠winner z → 0 ≤ (mind ε).reads.guards false (prepared z) i →
      (mind ε).reads.scores false (prepared z) i <
        (mind ε).reads.scores false (prepared z) (winner z) := by
  have hb := abs_lt.mp hz
  by_cases hp : 0<z
  · simp only [winner,hp,ite_true]
    constructor
    · rw [prepared_guard,prepared_score]; norm_num; linarith
    · intro i hi hg
      rw [prepared_guard,prepared_score] at hg
      rw [prepared_score,prepared_score]
      fin_cases i <;> norm_num at *
      all_goals linarith
  · have hn : z<0 := lt_of_le_of_ne (le_of_not_gt hp) hne
    simp only [winner,hp,ite_false]
    constructor
    · rw [prepared_guard,prepared_score]; norm_num; linarith
    · intro i hi hg
      rw [prepared_guard,prepared_score] at hg
      rw [prepared_score,prepared_score]
      fin_cases i <;> norm_num at *
      all_goals linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

/-- Each copy reads only its own actual strict-past action. The rule is
identical for every joint preparation and remains active after release. -/
def world (ε : ℝ) : PrimitiveWorld μ ℱ (fun _ : Bool ↦ (mind ε).sensed) where
  emit _ h _ a := ReadWitness.returned (fun _ ↦ 1) (h a)
  joint := by
    apply Measurable.of_eval
    intro a
    exact (ReadWitness.returned_measurable (fun _ ↦ 1)).comp
      (actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst))))
  progressive t := by
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.of_eval
    intro a
    exact (ReadWitness.returned_measurable (fun _ ↦ 1)).comp
      (actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst))))
  common_bound := .of_forall fun _ h _ ↦ ⟨2,by norm_num,fun t _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg ((ReadWitness.returned_bounds
      (fun _ ↦ 1) (actionPast t (h a).val) i).1.trans' (by norm_num))]
    exact (ReadWitness.returned_bounds (fun _ ↦ 1) _ i).2.trans (by norm_num [ReadWitness.slow])⟩
  nonnegative _ h _ a i := (ReadWitness.returned_bounds (fun _ ↦ 1) _ i).1.trans' (by norm_num)
  off_sensed _ _ _ _ _ hi := False.elim (hi (Finset.mem_univ _))

def group {ε : ℝ} (hε : 0 < ε) (Z : Bool → Ω → ℝ)
    (hZ : ∀ a, StronglyMeasurable[ℱ 0] (Z a)) :
    PrimitiveGroup μ ℱ Bool (fun _ ↦ 4) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit) Unit where
  member _ := mind ε
  admission _ := hsAdmissionOfConstant (data.admission admissible hε) (constantNoise ε)
  start a ω := (prepared (Z a ω)).val
  start_measurable a := by
    let : MeasurableSpace Ω := ℱ 0
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro c
    rcases c with c | (c | (c | c))
    · change Measurable (fun _ : Ω ↦ (0 : ℝ))
      exact measurable_const
    · exact measurable_const
    · dsimp [prepared]
      split_ifs <;> first
        | exact (hZ a).measurable
        | exact (hZ a).measurable.neg
        | exact measurable_const
    · exact measurable_const
  start_physical _ := .of_forall fun _ ↦ (prepared _).property
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := world ε

variable {ε : ℝ} (hε : 0 < ε) (Z : Bool → Ω → ℝ)
  (hZ : ∀ a, StronglyMeasurable[ℱ 0] (Z a)) (hB : BrownianFiltration μ ℱ B)

theorem first_release
    (r : PrimitiveGroup.NativeContinuation (group hε Z hZ) hB) (L : r.Regulator)
    (ω : Ω) (a : Bool) (hi : r.path a 0 ω = (prepared (Z a ω)).val)
    (hz : |Z a ω| < 1) (hne : Z a ω ≠ 0) :
    (L.observed.records 1 ω a false).val.val 0=(0,Sum.inl (winner (Z a ω))) := by
  have hs : (retractPath (processPath (r.continuous a) 1 ω)).IccExtend (by norm_num) 0 =
      prepared (Z a ω) := by
    rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ (by constructor <;> norm_num)]
    change physicalRetract (r.path a (Real.toNNReal 0) ω)=_
    rw [Real.toNNReal_zero,hi]
    exact Subtype.ext (physicalRetract_of_physical (prepared _).property)
  have hr : L.observed.nativeRelease 1 ω a false 0=0 := by
    change max ((L.observed.nativeSchedule 1 ω a false).release 0) (0:ℝ)=0
    rw [(L.observed.nativeSchedule 1 ω a false).initial_release]
    exact max_self 0
  have hw := prepared_wins ε hz hne
  have hm : L.observed.RaceMargin 1 ω a false 0 (winner (Z a ω)) 0 0 := by
    refine ⟨hr.le,by norm_num,?_,?_,?_⟩
    · intro t ht hlt i; rw [hr] at ht; linarith
    · change 0≤(mind ε).reads.guards false _ _
      rw [hs]; exact hw.1
    · intro t ht i hi' hg
      have ht0 : t=0 := le_antisymm ht.2 ht.1
      subst t
      change 0≤(mind ε).reads.guards false _ i at hg
      rw [hs] at hg
      constructor
      · change 0≤(mind ε).reads.guards false _ _
        rw [hs]; exact hw.1
      · change (mind ε).reads.scores false _ i < (mind ε).reads.scores false _ _
        rw [hs]; exact hw.2 i hi' hg
  obtain ⟨t,ht,hm⟩ := hm.native_mark L.observed
  have ht0 : t=0 := le_antisymm ht.2 ht.1
  simpa only [ht0] using hm

theorem exists_native_release [ℱ.IsRightContinuous]
    (hnull : ∀ s : Set Ω,μ s=0 → MeasurableSet[ℱ 0] s)
    (hprep : ∀ᵐ ω ∂μ,∀ a,|Z a ω|<1 ∧ Z a ω≠0) :
    ∃ (r : PrimitiveGroup.NativeContinuation (group hε Z hZ) hB) (L : r.Regulator),
      ∀ᵐ ω ∂μ,∀ a,(L.observed.records 1 ω a false).val.val 0=
        (0,Sum.inl (winner (Z a ω))) := by
  obtain ⟨r⟩ := (group hε Z hZ).exists_native_continuation hB hnull
  obtain ⟨L⟩ := r.exists_regulator hnull
  refine ⟨r,L,?_⟩
  filter_upwards [r.initial,hprep] with ω hi hp a
  exact first_release hε Z hZ hB r L ω a (hi a) (hp a).1 (hp a).2

end
end MindFormal.A640Standards.PreparedRelease
