import MindFormal.Example.A617Judgment.FiveNative
import MindFormal.Run.CountableContinuationRepair.Rows
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The numeric primitive coefficient and original stopped-bracket data
for J15, including the actual entering-bank event of measure one. -/
namespace MindFormal.A617Judgment.FiveContent
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : Native hB}

def entering (r : Native hB) : Set Ω := {ω | r.path () 0 ω = 0}

theorem entering_measurable : MeasurableSet (entering r) :=
  ((r.adapted () 0).mono (ℱ.le 0)).measurableSet_eq_fun stronglyMeasurable_const

theorem entering_mass : μ.real (entering r) = 1 := by
  have he : entering r =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [r.initial] with ω hω
    change (r.path () 0 ω = 0) = True
    exact propext (iff_true_intro (hω ()))
  rw [Measure.real, measure_congr he, measure_univ, ENNReal.toReal_one]

theorem smaller_box {s : MindState (Fin 5) 2 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (3077118 / 1000000000)
      (1319051 / 100000000) s) : Box s := by
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · intro i j
    exact (hs.2.2.1 i j).trans (by norm_num)
  · intro i b t
    exact (hs.2.2.2 i b t).trans (by norm_num)

def parameters (L : r.Regulator) : A595Finite.Parameters (nativeComplete L) () (1 / 2) where
  floor := native_floor L
  X := 101 / 100
  Xr := 101 / 100
  W := 3077118 / 1000000000
  v := 1319051 / 100000000
  X_pos := by norm_num
  W_pos := by norm_num
  v_pos := by norm_num
  trace_cap := le_rfl
  FW _ _ := 6134235 / 1000000000
  Fv _ _ _ := 26361 / 1000000
  FW_nonneg _ _ := by norm_num
  Fv_nonneg _ _ _ := by norm_num
  allowance _ := 1 / 100000
  allowance_nonneg _ := by norm_num
  stream := entering r
  measurable := entering_measurable
  failure := 0
  mass := by rw [entering_mass]; norm_num
  inputs := {u | (∀ i, u i ≤ 5) ∧ u 2 ≤ 4 / 5 ∧ u 3 ≤ 4 / 5}
  input := by
    intro ω _ t _
    change (∀ i, returned _ i ≤ 5) ∧ returned _ 2 ≤ 4 / 5 ∧ returned _ 3 ≤ 4 / 5
    exact ⟨fun i ↦ (returned_bounds _ i).2,
      (returned_primary _).2.1, (returned_primary _).2.2.2⟩
  trace_start := by
    intro ω hω i l
    change r.path () 0 ω = 0 at hω
    change mindTrace (r.path () 0 ω) i l ≤ _
    rw [hω]
    norm_num [mindTrace]
  relation := by
    intro s hs u q hu hui hq i j
    exact relation_bound (smaller_box hs) u q (fun i ↦ ⟨hu i, hui.1 i⟩) hq i j
  value := by
    intro s hs u q hu hui _ i b t
    cases t
    exact value_bound (smaller_box hs) u q ⟨hu 2, hui.2.1⟩ ⟨hu 3, hui.2.2⟩ i b
  activity_close := by
    intro ω hω i
    change r.path () 0 ω = 0 at hω
    change max (mindActivity (r.path () 0 ω) i) (1-mind.activity.g) + _ < _
    rw [hω]
    norm_num [mindActivity, mind, RationalMind.toInstance, data]
  relation_close := by
    intro ω hω i j
    change r.path () 0 ω = 0 at hω
    change |mindRelation (r.path () 0 ω) i j| + _ + _ < _
    rw [hω]
    norm_num [mindRelation]
  value_close := by
    intro ω hω i b t
    change r.path () 0 ω = 0 at hω
    change |mindValue (r.path () 0 ω) i b t| + _ + _ < _
    rw [hω]
    norm_num [mindValue]

/-- The sum is over the forty original independent coordinate sources. -/
theorem loading_enorm (z : InstanceArguments 5 2 Unit Unit) (c : Coord) :
    (∑' j : Noise, ‖mind.amplitude z c j‖ₑ ^ 2) ≤
      ENNReal.ofReal ((1 / 1000000:ℝ)^2) := by
  rw [tsum_fintype]
  calc
    _ = ENNReal.ofReal (∑ j : Noise, mind.amplitude z c j ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (loading_sq_all z c)

def noise (L : r.Regulator) : A595Finite.Noise (parameters L) where
  cap _ := (1 / 1000000:ℝ)^2*(1 / 2)
  cap_nonneg _ := by norm_num
  bounded := by
    intro ω _ c
    exact CountableContinuationRepair.bracket_before (nativeComplete L) () (1 / 2)
      (parameters L).stop ω c (1 / 1000000) (fun _ _ _ ↦ loading_enorm _ c)

end
end MindFormal.A617Judgment.FiveContent
