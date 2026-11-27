import MindFormal.Example.ReadWitnessBox
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReadWitness
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- A rational activity rectangle inside the existing coefficient box.
Links, values, focus and returned inputs retain their complete original ranges. -/
def supportBox (W : Fin 4 → Fin 4 → ℚ) (v : Fin 4 → Fin 2 → ℚ)
    (u lo hi : Fin 4 → ℚ) : RationalMind.Var 4 2 Unit Unit → ℚ × ℚ
  | .inl (.inr (.inl i)) => (lo i, hi i)
  | c => coefficientBox W v u c

/-- Kernel arithmetic for supports over a proposed activity rectangle.
These are coefficient checks, not support bounds assumed on a trajectory. -/
def SupportChecked (σ g α : ℚ) (W : Fin 4 → Fin 4 → ℚ)
    (v : Fin 4 → Fin 2 → ℚ) (race : Bool) (u lo hi load err : Fin 4 → ℚ) : Prop :=
  ∀ i,
    let e := RExpr.bound (supportBox W v u lo hi) ((data σ g α W v race).transformedE i)
    e.ok = true ∧ load i - err i ≤ e.lo ∧ e.hi ≤ load i + err i

instance (σ g α : ℚ) (W : Fin 4 → Fin 4 → ℚ) (v : Fin 4 → Fin 2 → ℚ)
    (race : Bool) (u lo hi load err : Fin 4 → ℚ) :
    Decidable (SupportChecked σ g α W v race u lo hi load err) := by
  unfold SupportChecked
  infer_instance

variable {σ g α : ℚ} {W : Fin 4 → Fin 4 → ℚ} {v : Fin 4 → Fin 2 → ℚ} {race : Bool}

/-- An arbitrary state in the original box and the proposed activity
rectangle is in the sound evaluator's coefficient domain. -/
theorem support_mem (u lo hi : Fin 4 → ℚ) (s : MindState (Fin 4) 2 Unit Unit)
    (hs : InCorridorBox (start σ g α W v race).val 1 1 (1 / 1000000) (1 / 1000000) s)
    (hx : ∀ i, (lo i : ℝ) ≤ mindActivity s i ∧ mindActivity s i ≤ (hi i : ℝ))
    (z q : Fin 4 → ℝ) (hz : ∀ i, (u i : ℝ) ≤ z i ∧ z i ≤ (u i : ℝ) + slow)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    RExpr.InBox (supportBox W v u lo hi) (Sum.elim s (Sum.elim z q)) := by
  intro c
  rcases c with (ij | (i | (iba | il))) | (i | i)
  · exact coefficient_mem u s hs z q hz hq _
  · exact hx i
  · exact coefficient_mem u s hs z q hz hq _
  · exact coefficient_mem u s hs z q hz hq _
  · exact coefficient_mem u s hs z q hz hq _
  · exact coefficient_mem u s hs z q hz hq _

variable (hD : (data σ g α W v race).Admissible)

/-- Sound rational support arithmetic for every original focus mode,
every returned input and every arbitrary state in the box intersection. -/
theorem support_bound (u lo hi load err : Fin 4 → ℚ)
    (checked : SupportChecked σ g α W v race u lo hi load err)
    (s : MindState (Fin 4) 2 Unit Unit)
    (hs : InCorridorBox (start σ g α W v race).val 1 1 (1 / 1000000) (1 / 1000000) s)
    (hx : ∀ i, (lo i : ℝ) ≤ mindActivity s i ∧ mindActivity s i ≤ (hi i : ℝ))
    (z q : Fin 4 → ℝ) (hz : ∀ i, (u i : ℝ) ≤ z i ∧ z i ≤ (u i : ℝ) + slow)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (i : Fin 4) :
    |assembledInputs (mind hD).drift z q s i - (load i : ℝ)| ≤ (err i : ℝ) := by
  have he := (RExpr.bound_sound (supportBox W v u lo hi)
    ((data σ g α W v race).transformedE i) (checked i).1).1 _
      (support_mem u lo hi s hs hx z q hz hq)
  rw [(data σ g α W v race).eval_transformedE hD] at he
  have hl : ((load i - err i : ℚ) : ℝ) ≤
      ((RExpr.bound (supportBox W v u lo hi) ((data σ g α W v race).transformedE i)).lo : ℝ) :=
    Rat.cast_le.mpr (checked i).2.1
  have hh : ((RExpr.bound (supportBox W v u lo hi)
      ((data σ g α W v race).transformedE i)).hi : ℝ) ≤ ((load i + err i : ℚ) : ℝ) :=
    Rat.cast_le.mpr (checked i).2.2
  push_cast at hl hh
  change _ ≤ assembledInputs (mind hD).drift z q s i ∧
    assembledInputs (mind hD).drift z q s i ≤ _ at he
  exact abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩

/-- Two cells suffice for the driven floor and the subsequent linked read. -/
def cut (k : ℕ) : ℝ := if k = 0 then 0 else if k = 1 then 1 else 10

/-- The declared cell endpoints are ordered; there is no selected native calendar. -/
theorem cut_ordered : Monotone cut := by
  intro a b hab
  unfold cut
  split_ifs <;> norm_num <;> omega

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
variable (u : Fin 4 → ℚ) (hu : ∀ i, 0 ≤ u i)
variable (hg : (1 / 100000000 : ℚ) ≤ g) (hc : DriftChecked σ g α W v race u)

/-- The original LoadComparison, with all of its fields discharged from
rational data and the all-history world bounds. No new comparison interface. -/
def comparison (load err : Fin 4 → ℚ) (hl : ∀ i, 0 ≤ load i)
    (checked : SupportChecked σ g α W v race u 0 1 load err) :
    LoadComparison (box hD G hG u hu hg hc) where
  cells := 2
  cut := cut
  ordered := cut_ordered
  first := by norm_num [cut]
  last := by norm_num [cut]
  load := fun _ i ↦ load i
  error := fun _ i ↦ err i
  load_nonneg := fun _ i ↦ by exact_mod_cast hl i
  start := 0
  startError := 0
  initial := by rintro s0 rfl i; norm_num [start,data,mindActivity]
  cellInputs := fun _ ↦ univ
  world_mem := fun _ _ _ _ _ _ _ _ ↦ mem_univ _
  support_bound := by
    rintro k hk s0 rfl s hs z q _ hz _ hq i
    exact support_bound hD u 0 1 load err checked s hs
      (by simpa only [Pi.zero_apply,Pi.one_apply,Rat.cast_zero,Rat.cast_one,box] using hs.1)
      z q hz hq i

variable (load err : Fin 4 → ℚ) (hl : ∀ i, 0 ≤ load i)
variable (checked : SupportChecked σ g α W v race u 0 1 load err)

/-- The reference is the constant-load, zero-start exponential comparison.
The cell split refines bounds without changing this reference or its mind. -/
theorem reference_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 10) (i : Fin 4) :
    (comparison hD G hG u hu hg hc load err hl checked).reference i t =
      (1 - Real.exp (-t)) * normalizedTarget (σ : ℝ) (g : ℝ) (fun j ↦ (load j : ℝ)) i := by
  simp [LoadComparison.reference,comparison,piecewiseComparison,comparisonWeight,
    experiment,mind,RationalMind.toInstance,data,cut,Finset.sum_range_succ,
    min_eq_left ht.2,min_eq_right ht.1]
  ring

/-- Exact two-cell error formula, retaining every coordinate in the pool. -/
theorem refinedError_eq (d : ℕ → Fin 4 → ℝ) (t : ℝ) (i : Fin 4) :
    (comparison hD G hG u hu hg hc load err hl checked).refinedError d i t =
      comparisonWeight 1 t 0 1 * comparisonTargetError σ (fun j ↦ (load j : ℝ)) (d 0) i +
      comparisonWeight 1 t 1 10 * comparisonTargetError σ (fun j ↦ (load j : ℝ)) (d 1) i +
      2 / 1000000000 := by
  simp [LoadComparison.refinedError,comparison,experiment,mind,RationalMind.toInstance,
    data,box,cut,Finset.sum_range_succ,div_eq_mul_inv]

/-- The two positive cell weights sum to the usual rising fraction. -/
theorem weights {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 10) :
    0 ≤ comparisonWeight 1 t 0 1 ∧ 0 ≤ comparisonWeight 1 t 1 10 ∧
    comparisonWeight 1 t 0 1 + comparisonWeight 1 t 1 10 = 1 - Real.exp (-t) := by
  refine ⟨comparisonWeight_nonneg (by norm_num) (by norm_num),
    comparisonWeight_nonneg (by norm_num) (by norm_num),?_⟩
  simp [comparisonWeight,min_eq_left ht.2,min_eq_right ht.1]

/-- With the initial coarse error constant across cells its exact time bill
is bounded by one full target allowance plus the reflected innovation. -/
theorem error_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 10) (i : Fin 4)
    (hn : 0 ≤ comparisonTargetError σ (fun j ↦ (load j : ℝ)) (fun j ↦ (err j : ℝ)) i) :
    (comparison hD G hG u hu hg hc load err hl checked).activityError i t ≤
      comparisonTargetError σ (fun j ↦ (load j : ℝ)) (fun j ↦ (err j : ℝ)) i +
      2 / 1000000000 := by
  change (comparison hD G hG u hu hg hc load err hl checked).refinedError
    (fun _ j ↦ (err j : ℝ)) i t ≤ _
  rw [refinedError_eq]
  have hw := (weights ht).2.2
  have he := Real.exp_pos (-t)
  nlinarith

end
end MindFormal.ReadWitness
