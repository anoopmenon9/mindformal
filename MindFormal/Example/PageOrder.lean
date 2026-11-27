import MindFormal.Example.PageRoleArithmetic
import MindFormal.Equations.FinitePulses
import MindFormal.Example.PageRoleNoise
set_option linter.style.header false

/-! Equal cue/role pulses in opposite orders, in one finite positive page mind. -/
namespace MindFormal.PageOrder
noncomputable section
open Set MeasureTheory Page PageFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Cue 0 and the sole command 1; both value elements and all noisy rows remain. -/
def parameters : Parameters 2 where
  activity := (PageRole.parameters (Equiv.refl _)).activity
  a := (PageRole.parameters (Equiv.refl _)).a
  m := (PageRole.parameters (Equiv.refl _)).m
  s := (PageRole.parameters (Equiv.refl _)).s
  rate := 1
  β := 1 / 100
  awareness := 5 / 100000000000
  attention := 1 / 10
  action := 1 / 100000000000
  pause := fun _ ↦ 1 / 100
  outputs := fun i ↦ decide (i = 1)
  saturated := false
  κ := PageDelivery.roleDelivery
  a_pos := by norm_num [PageRole.parameters]
  m_pos := by norm_num [PageRole.parameters]
  s_pos := by norm_num [PageRole.parameters]
  rate_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := by norm_num
  attention_nonneg := by norm_num
  action_nonneg := by norm_num
  pause_pos := fun _ ↦ by norm_num
  κ_nonnegative := PageDelivery.roleDelivery_nonnegative

def trainEnd : ℝ≥0 := 21 / 10
def blankStart : ℝ≥0 := 2
def queryLength : ℝ≥0 := 1 / 10000
def horizon : ℝ≥0 := trainEnd + queryLength
def relationCap : ℝ := 1 / 10000000
def queryCap : ℝ := 2 / 10000000
def noiseLevel : ℝ := 1 / 100000000000000
def plateauTarget : ℝ := 1 / 2 - parameters.activity.g
def learnedDose : ℝ := parameters.m / 20

def pulseStart (k : Bool) : ℝ := if k then 1 else 0
def pulseEnd (k : Bool) : ℝ := if k then 2 else 1
def atom (forward k : Bool) : Fin 2 := if k = forward then 1 else 0
def vector (forward k : Bool) (i : Fin 2) : ℝ := if i = atom forward k then 1 else 0
def cut := pulseCut pulseStart pulseEnd
def inputJump (forward : Bool) := pulseJump (vector forward)
def targetJump (forward : Bool) := pulseJump
  (fun k ↦ normalizedTarget parameters.activity.σ parameters.activity.g (vector forward k))
def display (forward : Bool) := stepSignal cut (inputJump forward)
def target (forward : Bool) := stepSignal cut (targetJump forward)
def error : ℝ := roleLinkError parameters 1 1 relationCap 2 noiseLevel noiseLevel trainEnd
def queryChange : ℝ := roleQueryChange parameters 1 queryCap queryLength (2 * noiseLevel)
def queryError : ℝ := error + queryChange

theorem pulse_order (k : Bool) : pulseStart k ≤ pulseEnd k := by
  cases k <;> norm_num [pulseStart, pulseEnd]
theorem pulse_disjoint : Pairwise fun k l ↦
    Disjoint (Ioc (pulseStart k) (pulseEnd k)) (Ioc (pulseStart l) (pulseEnd l)) := by
  intro k l h
  apply Set.disjoint_left.mpr
  intro t ht hl
  cases k <;> cases l <;> simp_all [pulseStart, pulseEnd]
  all_goals linarith

theorem cut_nonneg (k : Bool × Bool) : 0 ≤ cut k := by
  rcases k with ⟨k,l⟩
  cases k <;> cases l <;> norm_num [cut, pulseCut, pulseStart, pulseEnd]

theorem vector_target (forward k : Bool) (i : Fin 2) :
    normalizedTarget parameters.activity.σ parameters.activity.g (vector forward k) i =
      if i = atom forward k then plateauTarget else 0 := by
  cases forward <;> cases k <;> fin_cases i <;>
    norm_num [normalizedTarget, pool, vector, atom, parameters, PageRole.parameters,
      Fin.sum_univ_two, plateauTarget]

theorem display_bounds (forward : Bool) (s : ℝ) (i : Fin 2) :
    0 ≤ display forward s i ∧ display forward s i ≤ 1 :=
  pulse_bounds pulseStart pulseEnd (vector forward) (by norm_num) pulse_order pulse_disjoint
    (fun k i ↦ by simp [vector]; split_ifs <;> norm_num) s i

theorem display_model (forward : Bool) (s : ℝ) :
    normalizedTarget parameters.activity.σ parameters.activity.g (display forward s) =
      target forward s :=
  pulse_model pulseStart pulseEnd (vector forward) parameters.activity.g_pos.le
    pulse_order pulse_disjoint s

theorem plateau (forward k : Bool) {s : ℝ} (hs : s ∈ Ioc (pulseStart k) (pulseEnd k)) :
    display forward s = vector forward k ∧
      target forward s = fun i ↦ if i = atom forward k then plateauTarget else 0 := by
  refine ⟨pulse_value pulseStart pulseEnd _ pulse_order pulse_disjoint hs, ?_⟩
  change stepSignal (pulseCut pulseStart pulseEnd) (pulseJump _) s = _
  rw [pulse_value pulseStart pulseEnd _ pulse_order pulse_disjoint hs]
  ext i
  exact vector_target forward k i

theorem display_zero (forward : Bool) {s : ℝ} (hs : s ≤ 0 ∨ 2 < s) :
    display forward s = 0 := by
  apply pulse_zero pulseStart pulseEnd _ pulse_order
  intro k hk
  cases k <;> norm_num [pulseStart, pulseEnd] at hk <;> rcases hs with hs | hs <;> linarith

theorem variation_bound (forward : Bool) (s : ℝ) :
    jumpVariation cut (targetJump forward) s ≤ 2 := by
  have hn (k : Bool) : ‖normalizedTarget parameters.activity.σ parameters.activity.g
      (vector forward k)‖ ≤ (1 / 2 : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [vector_target]
    split_ifs <;> norm_num [plateauTarget, parameters, PageRole.parameters]
  simpa [cut, targetJump] using
    pulse_variation pulseStart pulseEnd _ (by norm_num : (0 : ℝ) ≤ 1 / 2) hn s

/-- Each atom appears once, for one unit, and the base delivery is (2,4)
for either order. Native returns may differ and are paid separately. -/
theorem same_totals (forward : Bool) :
    (∀ i : Fin 2, ∃! k : Bool, atom forward k = i) ∧
    (∀ k, pulseEnd k - pulseStart k = 1) ∧
    (∑ k : Bool, (pulseEnd k - pulseStart k) • parameters.κ (vector forward k)) = ![2,4] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases forward <;> fin_cases i <;> simp [atom]
  · intro k; cases k <;> norm_num [pulseStart, pulseEnd]
  · ext b
    cases forward <;> fin_cases b <;>
      norm_num [pulseStart, pulseEnd, parameters, PageDelivery.roleDelivery, vector, atom,
        Fin.sum_univ_two, Fintype.sum_bool]

/-- The finite page selector has a query after the ready blank. -/
def phase (t : ℝ) : Fin 4 :=
  if 0 < t ∧ t ≤ 1 then 0 else if 1 < t ∧ t ≤ 2 then 1 else if trainEnd < t then 2 else 3

def hasAct (hist : FiniteActionHistory (Fin 2)) : Bool :=
  decide (∃ n, (hist.val n).2 = Sum.inl 1)

theorem hasAct_measurable : Measurable hasAct := by
  have hm : MeasurableSet {h : FiniteActionHistory (Fin 2) | ∃ n, (h.val n).2 = Sum.inl 1} :=
    by
      have hh : MeasurableSet (⋃ n : ℕ, {h : FiniteActionHistory (Fin 2) |
          (h.val n).2 = Sum.inl 1}) := MeasurableSet.iUnion fun n ↦
        measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_subtype_coe |>.snd)
          measurable_const
      simpa only [Set.iUnion_ofPred] using hh
  have he : hasAct = fun h ↦ if (∃ n, (h.val n).2 = Sum.inl 1) then true else false := by
    ext h; simp [hasAct]
  rw [he]
  exact measurable_const.ite hm measurable_const

def menu (forward : Bool) (mode : Fin 4 × Bool) (i : Fin 2) : ℝ :=
  (if mode.1 = 0 then vector forward false i
    else if mode.1 = 1 then vector forward true i
    else if mode.1 = 2 then vector true false i else 0) +
    if mode.2 = true ∧ i = 1 then parameters.a else 0

variable {Ω : Type*} [MeasurableSpace Ω]

def world (forward : Bool) (B : EquationGround Ω (Coord 2)) :
    ConstructedWorld (mind parameters) B :=
  PageFamily.world parameters B
    (fun k ↦ menu forward ((Fintype.equivFin (Fin 4 × Bool)).symm k))
    (by intro k i; unfold menu vector; split_ifs <;> norm_num [parameters, PageRole.parameters])
    (fun t hist ↦ Fintype.equivFin (Fin 4 × Bool) (phase t, hasAct hist)) (by
      apply (measurable_of_finite (Fintype.equivFin (Fin 4 × Bool))).comp
      have ht : Measurable phase :=
        measurable_const.ite (measurableSet_lt measurable_const measurable_id |>.inter
          (measurableSet_le measurable_id measurable_const))
          (measurable_const.ite (measurableSet_lt measurable_const measurable_id |>.inter
            (measurableSet_le measurable_id measurable_const))
            (measurable_const.ite (measurableSet_lt measurable_const measurable_id)
              measurable_const))
      exact (ht.comp measurable_fst).prodMk (hasAct_measurable.comp measurable_snd))

theorem world_read (forward : Bool) (B : EquationGround Ω (Coord 2)) (t : ℝ)
    (hist : FiniteActionHistory (Fin 2)) (ω : Ω) :
    strictPastInput (world forward B).world t hist ω =
      menu forward (phase t, hasAct (actionPast t hist)) := by
  simp [world, PageFamily.world, strictPastInput, inputRead]

theorem phase_display (forward : Bool) {t : ℝ} (ht : t ≤ trainEnd) (i : Fin 2) :
    (if phase t = 0 then vector forward false i
    else if phase t = 1 then vector forward true i
    else if phase t = 2 then vector true false i else 0) = display forward t i := by
  by_cases h0 : 0 < t ∧ t ≤ 1
  · simpa [phase, h0] using (congrFun (plateau forward false h0).1 i).symm
  · by_cases h1 : 1 < t ∧ t ≤ 2
    · simpa [phase, h0, h1] using (congrFun (plateau forward true h1).1 i).symm
    · have hz : t ≤ 0 ∨ 2 < t := by
        by_cases hn : t ≤ 0
        · exact Or.inl hn
        · have hp : 0 < t := lt_of_not_ge hn
          have h1' : 1 < t := lt_of_not_ge (fun h ↦ h0 ⟨hp, h⟩)
          exact Or.inr (lt_of_not_ge (fun h ↦ h1 ⟨h1', h⟩))
      simp [phase, h0, h1, not_lt.mpr ht, display_zero forward hz]

theorem world_acquisition (forward : Bool) (B : EquationGround Ω (Coord 2)) {t : ℝ}
    (ht : t ≤ trainEnd) (hist : FiniteActionHistory (Fin 2)) (ω : Ω) (i : Fin 2) :
    0 ≤ strictPastInput (world forward B).world t hist ω i - display forward t i ∧
      strictPastInput (world forward B).world t hist ω i - display forward t i ≤ parameters.a := by
  have hb := phase_display forward ht i
  rw [world_read]
  change 0 ≤ _ - _ ∧ _ - _ ≤ parameters.a
  unfold menu
  rw [hb]
  split_ifs <;> simp [parameters.a_pos.le]

theorem world_query (forward : Bool) (B : EquationGround Ω (Coord 2)) {t : ℝ}
    (ht : (trainEnd : ℝ) < t) (hist : FiniteActionHistory (Fin 2)) (ω : Ω) (i : Fin 2) :
    |strictPastInput (world forward B).world t hist ω i - roleCueInput parameters 0 i| ≤
      parameters.a := by
  have ht2 : 2 < t := by norm_num [trainEnd] at ht; linarith
  rw [world_read]
  simp only [phase, show ¬ (0 < t ∧ t ≤ 1) by intro h; linarith [h.2],
    show ¬ (1 < t ∧ t ≤ 2) by intro h; linarith [h.2], ht, ↓reduceIte, menu]
  have he : vector true false i = roleCueInput parameters 0 i := by
    simp [vector, atom, roleCueInput, parameters, PageRole.parameters]
  norm_num only [Fin.reduceEq, ↓reduceIte]
  rw [he]
  split_ifs <;> simp [parameters.a_pos.le, abs_of_pos parameters.a_pos]

theorem world_blank (forward : Bool) (B : EquationGround Ω (Coord 2)) {t : ℝ}
    (ht : t ∈ Ioc (blankStart : ℝ) trainEnd) (hist : FiniteActionHistory (Fin 2))
    (ω : Ω) (i : Fin 2) : strictPastInput (world forward B).world t hist ω i ≤ parameters.a := by
  have hh := (world_acquisition forward B ht.2 hist ω i).2
  simpa [display_zero forward (Or.inr ht.1)] using hh

end
end MindFormal.PageOrder
