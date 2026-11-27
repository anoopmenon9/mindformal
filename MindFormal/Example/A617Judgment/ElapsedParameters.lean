import MindFormal.Example.A617Judgment.ElapsedData
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Primitive bounds for the two signed delay pairs. The shared F1 event
pays every original II / III coordinate and both native clock histories. -/
namespace MindFormal.A617Judgment.Elapsed
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {z late : Bool} {r : Native z late hB}

def entering (r : Native z late hB) : Set Ω := {ω | r.path () 0 ω = start z}

theorem entering_measurable : MeasurableSet (entering r) :=
  ((r.adapted () 0).mono (ℱ.le 0)).measurableSet_eq_fun stronglyMeasurable_const

theorem entering_mass : μ.real (entering r) = 1 := by
  have he : entering r =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [r.initial] with ω hω
    change (r.path () 0 ω = start z) = True
    exact propext (iff_true_intro (hω ()))
  rw [Measure.real,measure_congr he,measure_univ,ENNReal.toReal_one]

theorem smaller_box {s : MindState (Fin 5) 2 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (77 / 25000)
      (1319051 / 100000000) s) : FiveContent.Box s := by
  refine ⟨hs.1,hs.2.1,?_,?_⟩
  · intro i j
    exact (hs.2.2.1 i j).trans (by norm_num)
  · intro i b t
    exact (hs.2.2.2 i b t).trans (by norm_num)

def parameters (L : r.Regulator) : A595Finite.Parameters (complete L) () (1 / 2) where
  floor := floor L
  X := 101 / 100
  Xr := 101 / 100
  W := 77 / 25000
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
    change (∀ i, returned z _ i ≤ 5) ∧ returned z _ 2 ≤ 4 / 5 ∧ returned z _ 3 ≤ 4 / 5
    exact ⟨fun i ↦ (returned_bounds z _ i).2,
      (returned_primary z _).2.1,(returned_primary z _).2.2.2⟩
  trace_start := by
    intro ω hω i l
    change r.path () 0 ω = start z at hω
    change mindTrace (r.path () 0 ω) i l ≤ _
    rw [hω]
    norm_num [mindTrace,start]
  relation := by
    intro s hs u q hu hui hq i j
    exact FiveContent.relation_bound (smaller_box hs) u q
      (fun i ↦ ⟨hu i,hui.1 i⟩) hq i j
  value := by
    intro s hs u q hu hui _ i b t
    cases t
    exact FiveContent.value_bound (smaller_box hs) u q
      ⟨hu 2,hui.2.1⟩ ⟨hu 3,hui.2.2⟩ i b
  activity_close := by
    intro ω hω i
    change r.path () 0 ω = start z at hω
    change max (mindActivity (r.path () 0 ω) i) (1 - mind.activity.g) + _ < _
    rw [hω]
    dsimp only [mindActivity,start]
    split_ifs <;> norm_num [mind,data,FiveContent.data,RationalMind.toInstance]
  relation_close := by
    intro ω hω i j
    change r.path () 0 ω = start z at hω
    change |mindRelation (r.path () 0 ω) i j|+_ + _ < _
    rw [hω]
    dsimp only [mindRelation,start]
    split_ifs <;> norm_num
  value_close := by
    intro ω hω i b t
    change r.path () 0 ω = start z at hω
    change |mindValue (r.path () 0 ω) i b t|+_ + _ < _
    rw [hω]
    norm_num [mindValue,start]

def noise (L : r.Regulator) : A595Finite.Noise (parameters L) where
  cap _ := (1 / 1000000 : ℝ)^2 * (1 / 2)
  cap_nonneg _ := by norm_num
  bounded := by
    intro ω _ c
    exact CountableContinuationRepair.bracket_before (complete L) () (1 / 2)
      (parameters L).stop ω c (1 / 1000000) (fun _ _ _ ↦ FiveContent.loading_enorm (0,0,0) c)

theorem failure_bound (L : r.Regulator) : (noise L).failure ≤ 80 * Real.exp (-100) := by
  unfold A595Finite.Noise.failure
  apply (min_le_right _ _).trans
  change (0+∑ _k : Noise,CountableScopeRepair.rowPrice
    (1 / 100000) ((1 / 1000000 : ℝ)^2 * (1 / 2))) ≤ _
  norm_num [CountableScopeRepair.rowPrice,FiveContent.source_count]
  ring_nf
  exact le_rfl

def supportAllowance : ℝ := 19564 / 1000000

theorem support_bound {s : MindState (Fin 5) 2 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (77 / 25000)
      (1319051 / 100000000) s) (u q : Fin 5 → ℝ) (hu : 0 ≤ u)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin 5) :
    |assembledInputs mind.drift u q s i - u i| ≤ supportAllowance := by
  have hd := FiveContent.drive_bounds (hu i) (hq i) (mindValue s i)
  have hdrive : |FiveContent.drive (u i) (q i) (mindValue s i) - u i| ≤ 3 / 1000 := by
    apply abs_le.mpr
    constructor <;> linarith [hd.1,hd.2]
  have hresidue : |mind.drift.residue (mindTrace s i)| ≤ (1 / 1000 : ℝ) * (101 / 100) := by
    have he : mind.drift.residue (mindTrace s i) = (1 / 1000 : ℝ) * mindTrace s i () := by
      norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data,FiveContent.data]
    rw [he,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<1 / 1000)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [abs_of_nonneg (hs.2.1 i ()).1]
    exact (hs.2.1 i ()).2
  have hprediction : |∑ j, mindRelation s i j * mindActivity s j| ≤
      5 * (77 / 25000 : ℝ) * (101 / 100) := by
    calc
      _ ≤ ∑ j, |mindRelation s i j * mindActivity s j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 5, (77 / 25000 : ℝ) * (101 / 100) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (by simpa [mindRelation] using hs.2.2.1 i j)
          ((by rw [abs_of_nonneg (hs.1 j).1]; exact (hs.1 j).2))
          (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hraw : |(FiveContent.drive (u i) (q i) (mindValue s i) +
      mind.drift.residue (mindTrace s i) + ∑ j, mindRelation s i j * mindActivity s j) - u i| ≤
      supportAllowance := by
    calc
      _ = |(FiveContent.drive (u i) (q i) (mindValue s i) - u i) +
          mind.drift.residue (mindTrace s i) + ∑ j, mindRelation s i j * mindActivity s j| := by
            congr 1; ring
      _ ≤ |FiveContent.drive (u i) (q i) (mindValue s i) - u i| +
          |mind.drift.residue (mindTrace s i)| + |∑ j, mindRelation s i j * mindActivity s j| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by
        norm_num only [supportAllowance]
        linarith only [hdrive,hresidue,hprediction]
  change |max (FiveContent.drive (u i) (q i) (mindValue s i) +
    mind.drift.residue (mindTrace s i) + ∑ j, mindRelation s i j * mindActivity s j) 0 - u i| ≤ _
  have hh := abs_max_sub_max_le_abs
    (FiveContent.drive (u i) (q i) (mindValue s i) +
      mind.drift.residue (mindTrace s i) + ∑ j, mindRelation s i j * mindActivity s j) (u i) 0
  rw [max_eq_left (show (0 : ℝ) ≤ u i from hu i)] at hh
  exact hh.trans hraw

def comparison (L : r.Regulator) : A595Finite.Read (parameters L) where
  cells := 1
  cut k := if k = 0 then 0 else 1 / 2
  ordered := by intro i j hij; dsimp only; split_ifs <;> norm_num; omega
  first := rfl
  last := by norm_num
  load _ := load z
  error _ _ := 21 / 1000
  load_nonneg _ i := (load_bounds z i).1
  start i := mindActivity (start z) i
  startError _ := 0
  initial := by
    intro ω hω i
    change r.path () 0 ω = start z at hω
    change |mindActivity (r.path () 0 ω) i - mindActivity (start z) i| ≤ 0
    rw [hω,sub_self,abs_zero]
  cellInputs _ := {u | ∀ i, |u i - load z i| ≤ 1 / 1000}
  input := by
    intro ω _ k _ t _ i
    exact returned_close z _ i
  support := by
    intro k _ s hs u q hu _ hcell hq i
    have hf := support_bound hs u q hu hq i
    have he := abs_sub_le (assembledInputs mind.drift u q s i) (u i) (load z i)
    change |assembledInputs mind.drift u q s i - u i| ≤ supportAllowance at hf
    unfold supportAllowance at hf
    change |assembledInputs mind.drift u q s i - load z i| ≤ _
    linarith [hcell i]

def template (L : r.Regulator) : A595Finite.Template (complete L) () (1 / 2) where
  parameters := parameters L
  noise := noise L
  comparison := comparison L

end
end MindFormal.A617Judgment.Elapsed
