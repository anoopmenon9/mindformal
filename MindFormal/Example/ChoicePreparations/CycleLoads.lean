import MindFormal.Example.ChoicePreparations.CycleMenus

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def activityError : ℝ := 6/10000000
def lowerA (a b : ℝ) : ℝ := 1-a/50-201*b/50-153*activityError/25
def upperA (a b : ℝ) : ℝ := 1021001/1000000+a/50-199/50*max (b-activityError) 0+activityError/10
def lowerB (a b : ℝ) : ℝ := 1-101*a/50-b/50-153*activityError/25
def upperB (a b : ℝ) : ℝ := 1021001/1000000-99/50*max (a-activityError) 0+b/50+activityError/10

theorem row_error {s : MindState (Fin 6) 2 Unit Unit} (hs : InBox s) (i : Fin 6) :
    |(∑ j, mindRelation s i j * mindActivity s j) -
      ∑ j, (initialLink i j:ℝ)*mindActivity s j| ≤ (1/50)*∑ j, mindActivity s j := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← sub_mul, abs_mul, abs_of_nonneg (hs.1 j).1]
  have h := hs.2.2.1 i j
  rw [start_arrays.2.2.2] at h
  exact mul_le_mul_of_nonneg_right h (hs.1 j).1

/-- The exact cyclic coefficients and the derived inactive activities
give the four affine/clipped load bounds, for every native focus mode. -/
theorem loads {s : MindState (Fin 6) 2 Unit Unit} (hs : InBox s)
    (m : Fin 3) (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ ({0,1}:Set ℝ))
    (hsmall : ∀ i, i ∉ offered m → mindActivity s i ≤ activityError)
    {a b : ℝ} (ha : |mindActivity s (left m)-a| ≤ activityError)
    (hb : |mindActivity s (right m)-b| ≤ activityError) :
    lowerA a b ≤ assembledInputs mind.drift (input m) q s (left m) ∧
    assembledInputs mind.drift (input m) q s (left m) ≤ max (upperA a b) 0 ∧
    lowerB a b ≤ assembledInputs mind.drift (input m) q s (right m) ∧
    assembledInputs mind.drift (input m) q s (right m) ≤ max (upperB a b) 0 := by
  have hsum := sum_activity m (mindActivity s) hsmall
  have heA := abs_le.mp (row_error hs (left m))
  have heB := abs_le.mp (row_error hs (right m))
  rw [(menu_rows m (mindActivity s)).1] at heA
  rw [(menu_rows m (mindActivity s)).2] at heB
  have hca := hsmall (absent m) (menu_indices m).2.2.1
  have hxA := hs.1 (left m)
  have hxB := hs.1 (right m)
  have hxC := hs.1 (absent m)
  have hrA := hs.2.1 (left m) ()
  have hrB := hs.2.1 (right m) ()
  have hda := drive_bounds (u := input m (left m)) (hq (left m)) (mindValue s (left m))
  have hdb := drive_bounds (u := input m (right m)) (hq (right m)) (mindValue s (right m))
  have huA : input m (left m)=1 := by simp [input, (menu_indices m).1]
  have huB : input m (right m)=1 := by simp [input, (menu_indices m).2.1]
  rw [huA] at hda
  rw [huB] at hdb
  have hxa := abs_le.mp ha
  have hxb := abs_le.mp hb
  have hmA : max (a-activityError) 0 ≤ mindActivity s (left m) := by
    apply max_le <;> linarith
  have hmB : max (b-activityError) 0 ≤ mindActivity s (right m) := by
    apply max_le <;> linarith
  rw [inputs_eq, inputs_eq, huA, huB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_trans ?_ (le_max_left _ _)
    unfold lowerA
    linarith
  · apply max_le_max_right
    unfold upperA
    linarith
  · apply le_trans ?_ (le_max_left _ _)
    unfold lowerB
    linarith
  · apply max_le_max_right
    unfold upperB
    linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- These enclosures concern the run's own actual full-pool loads and
its exact target filters. No reference path or held-value replacement enters. -/
theorem actual_loads (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3)
    {z : Ω} (hz : (experiment G hG m).own.data.toPhysicalNoiseData.Good z)
    (hbox : ∀ t ∈ Icc (0:ℝ) (3/10), InBox (((experiment G hG m).supportHistory z).state t))
    (hn : ∀ t ∈ Icc (0:ℝ) (3/10), ∀ c,
      |((experiment G hG m).supportHistory z).driver t.toNNReal c| < allowance c)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/10)) :
    let D := (experiment G hG m).supportHistory z
    let a := D.targetConv (left m) t
    let b := D.targetConv (right m) t
    lowerA a b ≤ D.J t (left m) ∧ D.J t (left m) ≤ max (upperA a b) 0 ∧
    lowerB a b ≤ D.J t (right m) ∧ D.J t (right m) ≤ max (upperB a b) 0 := by
  let D := (experiment G hG m).supportHistory z
  have herr (i : Fin 6) : |mindActivity (D.state t) i-D.targetConv i t| ≤ activityError := by
    have h := D.activity_near_targetConv i (ϖ := 3/10000000) (t1 := 3/10)
      (fun s hs ↦ (hn s hs (.inr (.inl i))).le) t ht
    convert h using 1
    norm_num [activityError]
  have h := loads (hbox t ht) m (D.pulse t) (D.pulse_mem t)
    (fun i hi ↦ inactive_activity G hG m hz hbox hn ht i hi) (herr (left m)) (herr (right m))
  have hu : D.input t = input m := run_input G hG m hz t
  have hJ : D.J t = assembledInputs mind.drift (input m) (D.pulse t) (D.state t) := by
    change assembledInputs mind.drift (D.input t) (D.pulse t) (D.state t) = _
    rw [hu]
  change lowerA _ _ ≤ D.J t (left m) ∧ D.J t (left m) ≤ max (upperA _ _) 0 ∧
    lowerB _ _ ≤ D.J t (right m) ∧ D.J t (right m) ≤ max (upperB _ _) 0
  rw [hJ]
  exact h

end
end MindFormal.ChoicePreparations.Cycle
