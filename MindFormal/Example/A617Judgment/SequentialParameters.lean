import MindFormal.Example.A617Judgment.SequentialBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {different boost : Bool} {r : Native different boost hB}

def entering (r : Native different boost hB) : Set Ω := {ω | r.path () 0 ω = start}

theorem entering_measurable : MeasurableSet (entering r) :=
  ((r.adapted () 0).mono (ℱ.le 0)).measurableSet_eq_fun stronglyMeasurable_const

theorem entering_mass : μ.real (entering r) = 1 := by
  have he : entering r =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [r.initial] with ω hω
    change (r.path () 0 ω = start) = True
    exact propext (iff_true_intro (hω ()))
  rw [Measure.real,measure_congr he,measure_univ,ENNReal.toReal_one]

def parameters (L : r.Regulator) : A595Finite.Parameters (complete L) () (11 / 5) where
  floor := floor L
  X := 101 / 100
  Xr := 101 / 100
  W := 401 / 100
  v := 1 / 100
  X_pos := by norm_num
  W_pos := by norm_num
  v_pos := by norm_num
  trace_cap := le_rfl
  FW _ _ := 1 / 100000000
  Fv _ _ _ := 1 / 100000000
  FW_nonneg _ _ := by norm_num
  Fv_nonneg _ _ _ := by norm_num
  allowance _ := 1 / 1000000000
  allowance_nonneg _ := by norm_num
  stream := entering r
  measurable := entering_measurable
  failure := 0
  mass := by rw [entering_mass]; norm_num
  inputs := {u | ∀ i, 0 ≤ u i ∧ u i ≤ 2001}
  input := by
    intro ω _ t _ i
    change 0 ≤ returned different boost t (actionPast t (r.records ⌈t⌉₊ ω () false).val) i ∧
      returned different boost t (actionPast t (r.records ⌈t⌉₊ ω () false).val) i ≤ 2001
    exact returned_uniform different boost t _ i
  trace_start := by
    intro ω hω i l
    change r.path () 0 ω = start at hω
    change mindTrace (r.path () 0 ω) i l ≤ _
    rw [hω]
    norm_num [start,mindTrace]
  relation := by
    intro s hs u q _ hu hq i j
    exact relation_bound i j hs u q hu hq
  value := by
    intro s hs u q _ hu hq i b a
    cases a
    exact drift_bound (.inr (.inr (.inl (i,b,()))))
      ((checked).2.1 i b) hs u q hu hq
  activity_close := by
    intro ω hω i
    change r.path () 0 ω = start at hω
    change max (mindActivity (r.path () 0 ω) i)
      (1 - (mind).activity.g) + _ < _
    rw [hω]
    dsimp only [mindActivity,start]
    split_ifs <;> norm_num [mind,data,FiveContent.data,RationalMind.toInstance]
  relation_close := by
    intro ω hω i j
    change r.path () 0 ω = start at hω
    change |mindRelation (r.path () 0 ω) i j|+_ + _ < _
    rw [hω]
    dsimp only [mindRelation,start,links]
    split_ifs <;> norm_num
  value_close := by
    intro ω hω i b a
    change r.path () 0 ω = start at hω
    change |mindValue (r.path () 0 ω) i b a|+_ + _ < _
    rw [hω]
    norm_num [mindValue,start]

theorem loading_sq_all (s : InstanceArguments 5 2 Unit Unit) (c : FiveContent.Coord) :
    (∑ j, mind.amplitude s c j ^ 2) ≤ (1 / 1000000000000000 : ℝ)^2 := by
  by_cases hc : ∃ j, c = FiveContent.coordinate j
  · obtain ⟨j,rfl⟩ := hc
    have he (k : Noise) : mind.amplitude s (FiveContent.coordinate j) k ^ 2 =
        if k=j then (1 / 1000000000000000 : ℝ)^2 else 0 := by
      by_cases hk : k=j
      · subst k
        norm_num [mind,RationalMind.toInstance,data,FiveContent.data]
      · have hne : FiveContent.coordinate j ≠ FiveContent.coordinate k :=
          fun h ↦ hk (FiveContent.coordinate_injective h).symm
        simp [mind,RationalMind.toInstance,data,FiveContent.data,hne,hk]
    simp_rw [he]
    simp
  · have hn (j) : c ≠ FiveContent.coordinate j := fun h ↦ hc ⟨j,h⟩
    simp [mind,RationalMind.toInstance,data,FiveContent.data,hn]

theorem loading_enorm (s : InstanceArguments 5 2 Unit Unit) (c : FiveContent.Coord) :
    (∑' j : Noise, ‖mind.amplitude s c j‖ₑ ^ 2) ≤
      ENNReal.ofReal ((1 / 1000000000000000 : ℝ)^2) := by
  rw [tsum_fintype]
  calc
    _ = ENNReal.ofReal (∑ j : Noise, mind.amplitude s c j ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (loading_sq_all s c)

def noise (L : r.Regulator) : A595Finite.Noise (parameters L) where
  cap _ := (1 / 1000000000000000 : ℝ)^2 * (11 / 5)
  cap_nonneg _ := by norm_num
  bounded := by
    intro ω _ c
    exact CountableContinuationRepair.bracket_before (complete L) () (11 / 5)
      (parameters L).stop ω c (1 / 1000000000000000)
      (fun _ _ _ ↦ loading_enorm (0,0,0) c)

theorem failure_bound (L : r.Regulator) : (noise L).failure ≤ 1 / 1000000 := by
  have he : (1000000000 : ℝ) ≤ Real.exp (2500000000000 / 11) := by
    linarith [Real.add_one_le_exp (2500000000000 / 11 : ℝ)]
  have hh : Real.exp (-(2500000000000 / 11)) ≤ 1 / 1000000000 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  apply (min_le_right _ _).trans
  norm_num [A595Finite.Noise.failure,noise,parameters,CountableScopeRepair.rowPrice,
    A595Finite.Innovation,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ]
  linarith

def comparison (L : r.Regulator) : A595Finite.Read (parameters L) where
  cells := 1
  cut k := if k = 0 then 0 else 11 / 5
  ordered := by intro i j hij; dsimp only; split_ifs <;> norm_num; omega
  first := rfl
  last := by norm_num
  load _ _ := 0
  error _ _ := 3000
  load_nonneg _ _ := le_rfl
  start i := mindActivity (start) i
  startError _ := 0
  initial := by
    intro ω hω i
    change r.path () 0 ω = start at hω
    change |mindActivity (r.path () 0 ω) i - mindActivity (start) i| ≤ 0
    rw [hω,sub_self,abs_zero]
  cellInputs _ := univ
  input := fun _ _ _ _ _ _ ↦ mem_univ _
  support := by
    intro k _ s hs u q _ hu _ hq i
    have hc := (checked).2.2 i
    have he := (RExpr.bound_sound (coefficientBox) ((data).transformedE i)
      hc.1).1 _ (coefficient_mem hs u q hu hq)
    rw [(data).eval_transformedE admissible] at he
    have hb : ((RExpr.bound (coefficientBox)
        ((data).transformedE i)).mag : ℝ) ≤ (3000 : ℚ) := Rat.cast_le.mpr hc.2
    norm_num at hb
    change |assembledInputs (mind).drift u q s i - 0| ≤ 3000
    rw [sub_zero]
    exact (RExpr.abs_le_mag he).trans hb

def template (L : r.Regulator) : A595Finite.Template (complete L) () (11 / 5) where
  parameters := parameters L
  noise := noise L
  comparison := comparison L

end
end MindFormal.A617Judgment.Sequential
