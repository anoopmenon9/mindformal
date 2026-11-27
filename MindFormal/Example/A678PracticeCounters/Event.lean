import MindFormal.Example.A678PracticeCounters.Envelopes
import MindFormal.Run.A678PracticeCounters.Calculus
import MindFormal.Run.A617Judgment.ActivityRanges

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! F1 closes the actual original-row event from primitive coefficient
bounds. The stopping box is mathematical localization; it adds no cap or
regulator to links or values. All three trials use this same event. -/
namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {k : Fin 3} {r : Native k hB}

def entering (r : Native k hB) : Set Ω := {ω | r.path () 0 ω = start k}

theorem entering_measurable : MeasurableSet (entering r) :=
  ((r.adapted () 0).mono (ℱ.le 0)).measurableSet_eq_fun stronglyMeasurable_const

theorem entering_mass : μ.real (entering r) = 1 := by
  have he : entering r =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [r.initial] with ω hω
    change (r.path () 0 ω = start k) = True
    exact propext (iff_true_intro (hω ()))
  rw [Measure.real,measure_congr he,measure_univ,ENNReal.toReal_one]

def allowance : ℝ := 1 / 100000000000000

variable [ℱ.IsRightContinuous]

def parameters (L : r.Regulator) : A595Finite.Parameters (complete L) () (5 / 2) where
  floor := floor L
  X := 101 / 100
  Xr := 101 / 100
  W := 1 / 1000
  v := valueCap k
  X_pos := by norm_num
  W_pos := by norm_num
  v_pos := by fin_cases k <;> norm_num [valueCap]
  trace_cap := le_rfl
  FW _ _ := 1 / 10000
  Fv _ _ _ := valueRate k
  FW_nonneg _ _ := by norm_num
  Fv_nonneg _ _ _ := by fin_cases k <;> norm_num [valueRate]
  allowance _ := allowance
  allowance_nonneg _ := by norm_num [allowance]
  stream := entering r
  measurable := entering_measurable
  failure := 0
  mass := by rw [entering_mass]; norm_num
  inputs := {u | ∀ i, (base k i : ℝ) ≤ u i ∧ u i ≤ (base k i : ℝ) + small}
  input := by
    intro ω _ t _ i
    exact returned_bounds k _ i
  trace_start := by
    intro ω hω i l
    change r.path () 0 ω = start k at hω
    change mindTrace (r.path () 0 ω) i l ≤ _
    rw [hω]
    dsimp [start,data,mindTrace,initialActivity]
    split_ifs <;> norm_num
  relation := by
    intro s hs u q _ hu hq i j
    have h := drift_bound (.inl (i,j)) _ ((checked k).1 i j) hs u q hu hq
    norm_num at h
    exact h
  value := by
    intro s hs u q _ hu hq i b a
    fin_cases b
    cases a
    exact drift_bound (.inr (.inr (.inl (i,0,())))) _
      ((checked k).2 i) hs u q hu hq
  activity_close := by
    intro ω hω i
    change r.path () 0 ω = start k at hω
    change max (mindActivity (r.path () 0 ω) i) (1 - (mind k).activity.g) + _ < _
    rw [hω]
    fin_cases k <;> fin_cases i <;>
      norm_num [mindActivity,start,data,initialActivity,mind,RationalMind.toInstance,allowance]
  relation_close := by
    intro ω hω i j
    change r.path () 0 ω = start k at hω
    change |mindRelation (r.path () 0 ω) i j| + _ + _ < _
    rw [hω]
    norm_num [mindRelation,start,data,allowance]
  value_close := by
    intro ω hω i b a
    change r.path () 0 ω = start k at hω
    change |mindValue (r.path () 0 ω) i b a| + _ + _ < _
    rw [hω]
    fin_cases k <;> fin_cases i <;>
      norm_num [mindValue,start,data,initialValue,valueRate,valueCap,allowance]

theorem loading_enorm (k : Fin 3) (s : InstanceArguments 2 1 Unit Unit)
    (c : CoordinateIndex (Fin 2) 1 Unit Unit) :
    (∑' j : Unit, ‖(mind k).amplitude s c j‖ₑ ^ 2) ≤
      ENNReal.ofReal ((1 / 100000000000000000000 : ℝ)^2) := by
  rcases c with ij | (i | (iba | il)) <;>
    norm_num [mind,RationalMind.toInstance,data,Real.enorm_eq_ofReal_abs,tsum_fintype]
  all_goals rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num

def noise (L : r.Regulator) : A595Finite.Noise (parameters L) where
  cap _ := (1 / 100000000000000000000 : ℝ)^2 * (5 / 2)
  cap_nonneg _ := by norm_num
  bounded := by
    intro ω _ c
    exact bracket_before (complete L) () (5 / 2) (parameters L).stop ω c
      (1 / 100000000000000000000) (fun _ _ _ ↦ loading_enorm k (0,0,0) c)

omit [ℱ.IsRightContinuous] in
theorem failure_bound (L : r.Regulator) : (noise L).failure ≤ 1 / 1000000 := by
  have he : (100000000 : ℝ) ≤ Real.exp 200000000000 := by
    linarith [Real.add_one_le_exp (200000000000 : ℝ)]
  have hh : Real.exp (-200000000000) ≤ 1 / 100000000 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  apply (min_le_right _ _).trans
  norm_num [A595Finite.Noise.failure,noise,parameters,allowance,
    CountableScopeRepair.rowPrice,A595Finite.Innovation,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ]
  linarith

/-- This data is constructed on F1's event, never supplied to a tagged
existence statement. It includes the actual full native sharp path. -/
structure Certified (L : r.Regulator) (ω : Ω) where
  realization : SharpRealization (complete L) () ω
  initial : realization.path.state 0 = start k
  box : ∀ t ∈ Icc (0 : ℝ) (5 / 2),
    InCorridorBox 0 (101 / 100) (101 / 100) (1 / 1000) (valueCap k)
      (realization.path.state t)
  innovation : ∀ c (t : ℝ≥0), t ≤ 5 / 2 → |realization.path.driver t c| ≤ allowance

omit [ℱ.IsRightContinuous] in
theorem native_event (L : r.Regulator) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 1000000 ≤ μ.real good ∧
      ∀ ω ∈ good, Nonempty (Certified L ω) := by
  obtain ⟨good,hm,hs,hp,he⟩ := (noise L).event
  refine ⟨good,hm,(by linarith [failure_bound L]),fun ω hω ↦ ?_⟩
  obtain ⟨R,_,hb,hn⟩ := he ω hω
  refine ⟨⟨R,?_,?_,hn⟩⟩
  · rw [R.state,Real.toNNReal_zero]
    exact hs hω
  · intro t ht
    rw [R.state]
    exact hb t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)

end
end MindFormal.A678PracticeCounters
