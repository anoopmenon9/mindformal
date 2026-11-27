import MindFormal.Example.BaseInstance
import MindFormal.Run.ComparisonCertificate
set_option linter.style.header false

/-! A fully instantiated test of the new comparison interface. This is an
explicitly quiet one-content corner, not J15's five-content moving witness:
gain is constant, presence/delivery vanish, and both native scores are zero.
All required innovations remain positive and independent. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def comparisonCornerStart : PhysicalState 1 1 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inl _) => 1 / 4
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 1 / 4,
    by constructor <;> intros <;> norm_num [mindActivity, mindTrace]⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The corner's constant input is proved causal for every action history. -/
def comparisonCornerWorld (G : EquationGround Ω (Fin 3)) :
    ConstructedWorld (baseInstance (1 / 10000)) G where
  world := fun _ _ _ ↦ fun _ ↦ 1
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨1, by norm_num, fun _ _ ↦ by norm_num [strictPastInput]⟩ }
  nonnegative := fun _ _ _ _ _ _ ↦ by norm_num [strictPastInput]
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- All StateExperiment fields, including admission, are constructed from a
completed Brownian ground. Radius/clamp fields do not bound the global own run. -/
def comparisonCornerExperiment (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    StateExperiment Ω 1 1 Unit Unit (Fin 3) where
  mind := baseInstance (1 / 10000)
  admission := base_admission _ (by norm_num)
  ground := G
  completed := hG
  world := comparisonCornerWorld G
  start := ⟨fun _ ↦ comparisonCornerStart, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 1 / 100
  radius := 2
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1 / 100
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ 1 / 10000
  bound_pos := fun _ ↦ by norm_num
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      norm_num [baseInstance, baseMatrix, Fin.sum_univ_succ]

/-- Every coefficient, world and closure field of OwnBox is discharged.
The certificate includes both binary focus modes despite quiet native scores. -/
def comparisonCornerBox (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    OwnBox (comparisonCornerExperiment G hG) (1 / 100) where
  starts := {comparisonCornerStart}
  inputs := {fun _ ↦ 1}
  X := 1
  Xr := 1
  ρW := 1
  ρv := 1
  KW := 1 / 2
  Kv := 0
  ϖx := 1 / 100
  ϖW := 1 / 100
  ϖv := 1 / 100
  lam := 1
  allowance := fun _ ↦ 1 / 100
  loading := fun _ ↦ 1 / 10000
  allowance_pos := fun _ ↦ by norm_num
  allowance_x := fun _ ↦ le_rfl
  allowance_W := fun _ _ ↦ le_rfl
  allowance_v := fun _ _ _ ↦ le_rfl
  trace_cap := le_rfl
  trace_start := by
    rintro s0 rfl i l
    norm_num [comparisonCornerStart, mindTrace]
  rate_cap := fun _ ↦ le_rfl
  KW_nonneg := by norm_num
  Kv_nonneg := le_rfl
  relation_cap := by
    rintro s0 rfl s hs u q _ _ _ i j
    have hx := hs.1 i
    have hw := hs.2.2.1 i j
    change |mindRelation s i j - 0| ≤ 1 at hw
    rw [sub_zero] at hw
    change |((1 - 1 / 2) * 0 * _ + 1 / 2 * mindActivity s i *
      (0 - mindRelation s i j)) * 1| ≤ 1 / 2
    simp only [mul_zero, zero_mul, zero_add, zero_sub, mul_neg, mul_one, abs_neg,
      abs_mul, abs_of_nonneg hx.1]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [mul_le_mul hx.2 hw (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  value_cap := by
    intros
    change |0 * 1 * _| ≤ 0
    simp
  loading_cap := by
    intro _ _ _ _ _ _ _ _ _ _ c
    rcases c with c | (c | (c | c)) <;>
      norm_num [comparisonCornerExperiment, baseInstance, baseMatrix, Fin.sum_univ_succ]
  close_W := by norm_num
  close_v := by norm_num
  close_x := by
    rintro s0 rfl i
    norm_num [comparisonCornerStart, mindActivity, comparisonCornerExperiment,
      baseInstance, EquationInstance.drift, oneContentDriftData]
  stream := univ
  stream_measurable := MeasurableSet.univ
  failure := 0
  stream_mass := by
    let := G.probability
    change 1 - 0 ≤ G.μ.real univ
    simp
  start_mem := fun _ _ ↦ rfl
  world_mem := fun _ _ _ _ _ _ ↦ rfl

/-- The explicit one-cell comparison uses load one, support allowance two,
and exact initial activity one quarter. No solved path or target is supplied. -/
def comparisonCornerLoads (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    LoadComparison (comparisonCornerBox G hG) where
  cells := 1
  cut := fun k ↦ (k : ℝ) / 100
  ordered := fun _ _ h ↦ div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  first := by norm_num
  last := by norm_num
  load := fun _ _ ↦ 1
  error := fun _ _ ↦ 2
  load_nonneg := fun _ _ ↦ by norm_num
  start := fun _ ↦ 1 / 4
  startError := fun _ ↦ 0
  initial := by rintro s0 rfl i; norm_num [comparisonCornerStart, mindActivity]
  cellInputs := fun _ ↦ univ
  world_mem := fun _ _ _ _ _ _ _ _ ↦ mem_univ _
  support_bound := by
    rintro k hk s0 rfl s hs u q hu rfl _ hq i
    have hx : 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 1 := hs.1 i
    have hw := hs.2.2.1 i i
    change |mindRelation s i i - 0| ≤ 1 at hw
    rw [sub_zero] at hw
    have hprod : |mindRelation s i i * mindActivity s i| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hx.1]
      exact (mul_le_mul hw hx.2 hx.1 (by norm_num)).trans_eq (by norm_num)
    have hqi : |q i| ≤ 1 := by
      have hh : q i = 0 ∨ q i = 1 := by simpa only [mem_insert_iff, mem_singleton_iff] using hq i
      rcases hh with h | h <;> rw [h] <;> norm_num
    have he := (abs_add_le (q i) (mindRelation s i i * mindActivity s i)).trans
      (add_le_add hqi hprod)
    have hm := abs_max_sub_max_le_abs (1 + q i + mindRelation s i i * mindActivity s i) 1 0
    change |max (1 + q i + 0 + (∑ j : Fin 1, mindRelation s i j * mindActivity s j)) 0 - 1| ≤ 2
    have hi : i = 0 := Fin.eq_zero i
    subst i
    have hh : |1 + q 0 + mindRelation s 0 0 * mindActivity s 0 - 1| ≤ 2 := by
      convert he using 1 <;> congr 1 <;> ring
    simpa only [Fin.sum_univ_one, max_eq_left (by norm_num : (0 : ℝ) ≤ 1), add_zero]
      using hm.trans hh

/-- The comparison curve is identically 1/4 on its entire declared horizon. -/
theorem comparisonCorner_reference (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 100)) (i : Fin 1) :
    (comparisonCornerLoads G hG).reference i t = 1 / 4 := by
  norm_num [LoadComparison.reference, piecewiseComparison, comparisonWeight,
    comparisonCornerLoads, comparisonCornerExperiment, baseInstance, oneContentDriftData,
    normalizedTarget, pool, Fin.sum_univ_one, min_eq_left ht.2, min_eq_right ht.1]
  ring

/-- The complete target, initial-state and own-noise bill is at most 1/20. -/
theorem comparisonCorner_error (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 100)) (i : Fin 1) :
    (comparisonCornerLoads G hG).activityError i t ≤ 1 / 20 := by
  have he := Real.add_one_le_exp (-t)
  norm_num [LoadComparison.activityError, comparisonTargetError, comparisonPool,
    comparisonWeight, comparisonCornerLoads, comparisonCornerBox, comparisonCornerExperiment,
    baseInstance, oneContentDriftData, pool, Fin.sum_univ_one,
    min_eq_left ht.2, min_eq_right ht.1]
  linarith [ht.2]

/-- All four coordinate bounds pay at most 1/100 in total failure probability.
Charging the noise-free trace row too only makes this witness's bound looser. -/
theorem comparisonCorner_failure (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) :
    (comparisonCornerBox G hG).errorProbability ≤ 1 / 100 := by
  have he : (1000 : ℝ) ≤ Real.exp 500000 := by
    linarith [Real.add_one_le_exp (500000 : ℝ)]
  have hh : Real.exp (-500000) ≤ 1 / 1000 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  apply (min_le_right _ _).trans
  change 0 + (∑ c ∈ Finset.univ.filter (fun _ : CoordinateIndex (Fin 1) 1 Unit Unit ↦
    (1 / 10000 : ℝ) ≠ 0), 2 * Real.exp (-((1 / 100 : ℝ)^2 /
      (2 * (1 / 10000 : ℝ)^2 * (1 / 100 : ℝ))))) ≤ 1 / 100
  norm_num [CoordinateIndex]
  linarith

/-- Nonvacuity of the shared interface: with only the primitive completed
Brownian ground supplied, the computed corner has mass at least 99/100 on
which every read is at least 1/5 throughout the positive horizon. This is
the named quiet corner above, not the missing J15 moving-mind witness. -/
theorem comparisonCorner_event (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ (99 / 100 : ℝ) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) (1 / 100), ∀ i : Fin 1,
        (1 / 5 : ℝ) ≤ ((comparisonCornerExperiment G hG).supportHistory ω).x t i := by
  obtain ⟨good, hgm, -, hmass, he⟩ := (comparisonCornerLoads G hG).event le_rfl
  refine ⟨good, hgm, ?_, ?_⟩
  · have hf := comparisonCorner_failure G hG
    change 1 - (comparisonCornerBox G hG).errorProbability ≤ G.μ.real good at hmass
    linarith
  · intro ω hω t ht i
    have hh := he ω hω t (by simpa using ht) i
    rw [comparisonCorner_reference G hG ht] at hh
    have hb := comparisonCorner_error G hG ht i
    have hl := (abs_le.mp hh).1
    linarith

end
end MindFormal
