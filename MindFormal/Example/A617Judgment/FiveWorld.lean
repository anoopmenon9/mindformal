import MindFormal.Example.A617Judgment.FiveContent
import MindFormal.Run.ComparisonRace
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.PhysicalNativeReads
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! J15's strict-past feedback program on its original forty-source ground.
This constructs the experiment, without supplying a successful read as data. -/
namespace MindFormal.A617Judgment.FiveContent
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The three conditional streams in their original content order. -/
def inputVector (k : Fin 3) (i : Fin 5) : ℝ :=
  if i=0 then (if k=2 then 5 else 4) else if i=1 then 1
  else if i=2 then (k.val+1)/5 else if i=3 then (k.val+2)/5 else 1

/-- Capped count of the first two native acts in the supplied strict past. -/
def returned (h : FiniteActionHistory (Fin 5)) : Fin 5 → ℝ :=
  if (h.val 0).2 = Sum.inr () then inputVector 0
  else if (h.val 1).2 = Sum.inr () then inputVector 1 else inputVector 2

theorem input_bounds (k : Fin 3) (i : Fin 5) :
    0 ≤ inputVector k i ∧ inputVector k i ≤ 5 := by
  fin_cases k <;> fin_cases i <;> norm_num [inputVector]

theorem returned_bounds (h : FiniteActionHistory (Fin 5)) (i : Fin 5) :
    0 ≤ returned h i ∧ returned h i ≤ 5 := by
  unfold returned
  split_ifs <;> exact input_bounds _ i

theorem returned_measurable : Measurable returned := by
  have hm (j : ℕ) : MeasurableSet {h : FiniteActionHistory (Fin 5) |
      (h.val j).2 = Sum.inr ()} :=
    (((measurable_pi_apply j).comp measurable_subtype_coe).snd
      (measurableSet_singleton (Sum.inr ())))
  exact Measurable.ite (hm 0) measurable_const
    (Measurable.ite (hm 1) measurable_const measurable_const)

theorem coordinate_injective : Function.Injective coordinate := by
  intro j k h
  cases j with
  | inl j => cases k with
    | inl k => simpa only [coordinate, Sum.inl.injEq] using h
    | inr k => cases k <;> simp [coordinate] at h
  | inr j => cases j with
    | inl j => cases k with
      | inl k => simp [coordinate] at h
      | inr k => cases k with
        | inl k => simpa only [coordinate, Sum.inr.injEq, Sum.inl.injEq] using h
        | inr k => simp [coordinate] at h
    | inr j => cases k with
      | inl k => simp [coordinate] at h
      | inr k => cases k with
        | inl k => simp [coordinate] at h
        | inr k => simpa only [coordinate, Sum.inr.injEq, Sum.inl.injEq] using h

/-- Each of the forty scalar innovations uses one distinct original source. -/
theorem loading_sq (c : Coord) :
    (∑ j, mind.amplitude (0,0,0) c j ^ 2) ≤ (1/1000000:ℝ)^2 := by
  by_cases hc : ∃ j, c = coordinate j
  · obtain ⟨j,rfl⟩ := hc
    have he (k : Noise) : mind.amplitude (0,0,0) (coordinate j) k ^ 2 =
        if k=j then (1/1000000:ℝ)^2 else 0 := by
      by_cases hk : k=j
      · subst k
        norm_num [mind,RationalMind.toInstance,data]
      · have hne : coordinate j ≠ coordinate k :=
          fun h ↦ hk (coordinate_injective h).symm
        simp [mind,RationalMind.toInstance,data,hne,hk]
    simp_rw [he]
    simp
  · have hn (j) : c ≠ coordinate j := fun h ↦ hc ⟨j,h⟩
    simp [mind,RationalMind.toInstance,data,hn]

theorem source_count : Fintype.card Noise = 40 := by decide

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The program reads the strict past, is jointly progressive in that history,
and is bounded over every counterfactual chronological action history. -/
def world (G : EquationGround Ω Noise) : ConstructedWorld mind G where
  world := fun _ h _ ↦ returned h
  causal := {
    joint := (returned_measurable.comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (returned_measurable.comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨5,by norm_num,fun t _ ↦ by
        apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 5)).mpr
        intro i
        change ‖returned (actionPast t h) i‖ ≤ 5
        rw [Real.norm_eq_abs, abs_of_nonneg (returned_bounds _ _).1]
        exact (returned_bounds _ _).2⟩ }
  nonnegative := fun _ h _ t _ i ↦ (returned_bounds (actionPast t h) i).1
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- A zero physical preparation; every learned coordinate subsequently moves. -/
def start : PhysicalState 5 2 Unit Unit :=
  ⟨0,by constructor <;> intros <;> norm_num [mindActivity,mindTrace]⟩

/-- The finite native solver is supplied only primitive construction data.
Its numerical radius is an artificial noise-construction box, not a state cap. -/
def experiment (G : EquationGround Ω Noise) (hG : CompletedEquationGround G) :
    StateExperiment Ω 5 2 Unit Unit Noise where
  mind := mind
  admission := admitted
  ground := G
  completed := hG
  world := world G
  start := ⟨fun _ ↦ start, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 1/2
  radius := 2
  radius_pos := by norm_num
  inputBound := 5
  allow := fun _ _ ↦ 1/100000
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ 1/1000000
  bound_pos := fun _ ↦ by norm_num
  amp_bound := by
    intro c z _ _ _
    exact loading_sq c

/-- The action bar is reached at every physical state by the sole output;
all other output guards are strictly negative. This is a property of native
V, not an externally supplied act history. -/
theorem action_guards (s : PhysicalState 5 2 Unit Unit) :
    0 ≤ mind.reads.guards false s 4 ∧
      ∀ i : Fin 5, i ≠ 4 → mind.reads.guards false s i < 0 := by
  constructor
  · simpa [PhysicalNativeReads.guards,physicalReadState,mind,data,
      RationalMind.toInstance,RationalMind.readMap,linearRead_apply] using s.property.1 4
  · intro i hi
    simp [PhysicalNativeReads.guards,mind,data,RationalMind.toInstance,hi]

theorem focus_guards (s : PhysicalState 5 2 Unit Unit) (i : Fin 5) :
    0 ≤ mind.reads.guards true s i := by
  simpa [PhysicalNativeReads.guards,physicalReadState,mind,data,
    RationalMind.toInstance,RationalMind.readMap,linearRead_apply] using s.property.1 i

end
end MindFormal.A617Judgment.FiveContent
