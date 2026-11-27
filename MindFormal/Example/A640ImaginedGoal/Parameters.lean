import MindFormal.Example.A640ImaginedGoal.Bounds
import MindFormal.Example.A640ImaginedGoal.World
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Source-specific instantiation of the installed F1 certificate. All
eighteen original innovation rows are priced; the three D4 rows are not
additional noise trials. The absolute box does not alter the equations. -/
namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {access : Bool} {ε strength h : ℝ} {hε : 0 < ε} {hs : 0 < strength}
  {hh : 0 < h} {hh1 : h ≤ 1} {r : Native access hε hs hh hh1 hB}

def entering (r : Native access hε hs hh hh1 hB) : Set Ω :=
  {ω | r.path () 0 ω = initial access h}

theorem entering_measurable : MeasurableSet (entering r) :=
  ((r.adapted () 0).mono (ℱ.le 0)).measurableSet_eq_fun stronglyMeasurable_const

theorem entering_mass : μ.real (entering r) = 1 := by
  have he : entering r =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [r.initial] with ω hω
    change (r.path () 0 ω = initial access h) = True
    exact propext (iff_true_intro (hω ()))
  rw [Measure.real, measure_congr he, measure_univ, ENNReal.toReal_one]

variable [ℱ.IsRightContinuous]

def parameters (L : r.Regulator) (hs3 : strength ≤ 3) (H : ℝ≥0)
    (hH : (H : ℝ) ≤ 1 / 1000) (b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1 / 1000) :
    A595Finite.Parameters (complete L) () H where
  floor := ordinaryFloor L
  X := 2
  Xr := 2
  W := 2
  v := 2
  X_pos := by norm_num
  W_pos := by norm_num
  v_pos := by norm_num
  trace_cap := le_rfl
  FW _ _ := 48
  Fv _ _ _ := 150
  FW_nonneg _ _ := by norm_num
  Fv_nonneg _ _ _ := by norm_num
  allowance _ := b
  allowance_nonneg _ := hb
  stream := entering r
  measurable := entering_measurable
  failure := 0
  mass := by rw [entering_mass]; norm_num
  inputs := inputBox
  input := by
    intro ω _ t _ i
    change 0 ≤ returned access _ i ∧ returned access _ i ≤ 1
    exact returned_bounds access _ i
  trace_start := by
    intro ω hω i l
    change r.path () 0 ω = initial access h at hω
    change mindTrace (r.path () 0 ω) i l ≤ 2
    rw [hω]
    cases access <;> fin_cases i <;> norm_num [mindTrace, initial]
  relation := by
    intro s hbox u q _ hu hq i j
    change |assembledDrift (mind access ε strength h).drift u q s _| ≤ 48
    rw [field_eq access ε strength h u q s (box_physical hbox)]
    exact field_relation_bound access hs.le hs3 hu hq hbox i j
  value := by
    intro s hbox u q _ hu _ i b a
    cases a
    change |assembledDrift (mind access ε strength h).drift u q s _| ≤ 150
    rw [field_eq access ε strength h u q s (box_physical hbox)]
    exact field_value_bound access strength hu q hbox i b
  activity_close := by
    intro ω hω i
    change r.path () 0 ω = initial access h at hω
    change max (mindActivity (r.path () 0 ω) i)
      (1 - (mind access ε strength h).activity.g) + 2 * b < 2
    change max (mindActivity (r.path () 0 ω) i)
      (1 - (mind access ε strength h).drift.activity.g) + 2 * b < 2
    rw [hω, (activity_eq access ε strength h).2.2.1]
    have hx : mindActivity (initial access h) i ≤ 9 / 10 := by
      cases access <;> fin_cases i <;> norm_num [mindActivity, initial]
      linarith
    have hm := max_le hx (le_refl (9 / 10 : ℝ))
    norm_num only [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num]
    linarith
  relation_close := by
    intro ω hω i j
    change r.path () 0 ω = initial access h at hω
    change |mindRelation (r.path () 0 ω) i j| + (H : ℝ) * 48 + b < 2
    rw [hω]
    cases access <;> dsimp only [mindRelation, initial] <;>
      split_ifs <;> norm_num <;> linarith
  value_close := by
    intro ω hω i b' a
    change r.path () 0 ω = initial access h at hω
    change |mindValue (r.path () 0 ω) i b' a| + (H : ℝ) * 150 + b < 2
    rw [hω]
    cases access <;> dsimp only [mindValue, initial] <;>
      split_ifs <;> norm_num <;> linarith

theorem loading_sq (access : Bool) (ε strength h : ℝ)
    (s : InstanceArguments 3 2 Unit Unit) (c : Coord) :
    (∑ j : Coord, (mind access ε strength h).amplitude s c j ^ 2) ≤ ε ^ 2 := by
  rw [amplitude_eq]
  rcases c with ij | (i | (ibt | il))
  · simp [PageFamily.matrix]
  · simp [PageFamily.matrix]
  · simp [PageFamily.matrix]
  · simp [PageFamily.matrix, sq_nonneg]

theorem loading_enorm (access : Bool) (ε strength h : ℝ)
    (s : InstanceArguments 3 2 Unit Unit) (c : Coord) :
    (∑' j : Coord, ‖(mind access ε strength h).amplitude s c j‖ₑ ^ 2) ≤
      ENNReal.ofReal (ε ^ 2) := by
  rw [tsum_fintype]
  calc
    _ = ENNReal.ofReal (∑ j : Coord, (mind access ε strength h).amplitude s c j ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (loading_sq access ε strength h s c)

def noise (L : r.Regulator) (hs3 : strength ≤ 3) (H : ℝ≥0)
    (hH : (H : ℝ) ≤ 1 / 1000) (b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1 / 1000) :
    A595Finite.Noise (parameters L hs3 H hH b hb hb1) where
  cap _ := ε ^ 2 * H
  cap_nonneg _ := mul_nonneg (sq_nonneg _) H.coe_nonneg
  bounded := by
    intro ω _ c
    exact CountableContinuationRepair.bracket_before (complete L) () H
      (parameters L hs3 H hH b hb hb1).stop ω c ε
      (fun _ _ _ ↦ loading_enorm access ε strength h _ c)

end
end MindFormal.A640ImaginedGoal
