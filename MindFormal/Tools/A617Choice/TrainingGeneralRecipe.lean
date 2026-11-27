import MindFormal.Tools.A617Choice.TrainingFamilyDoses
import MindFormal.Tools.A617Choice.TrainingTerminal

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.GeneralTuning
noncomputable section
open Set Finset A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Primitive delivered data and their independently computed dose
inverse. This record contains no actual state, noise event or native act. -/
structure ProfileRecipe (A : ℝ) {J : Type*} {d : ℕ} (z b : J → Fin d → ℝ) where
  ε : ℝ
  γ : ℝ
  x : ℝ
  q : ℝ
  D : ℝ
  ε_pos : 0 < ε
  γ_pos : 0 < γ
  x_pos : 0 < x
  q_pos : 0 < q
  D_nonneg : 0 ≤ D
  target : J → Fin 2 → Fin d → ℝ
  target_pos : ∀ j k i, 0 < target j k i
  reward : J → Fin 2 → Fin d → ℝ
  reward_bounds : ∀ j k i, 0 ≤ reward j k i ∧ reward j k i ≤ D
  inverse : ∀ j k i,
    bank (meanFactor 1 A (if k = 0 then x else 2 * x))
      (contrastFactor 1 A q (if k = 0 then x else 2 * x)) (reward j k) i = target j k i
  support : ∀ j i, ε + target j 0 i = z j i
  requirement : ∀ j i, 1 - γ * target j 0 i + γ * target j 1 i = b j i

/-- All finite positive support/requirement collections share one drive
floor, signed read calibration, reset rate and pair of unequal learning
doses. Only the delivered episodes differ across preparations. -/
theorem profile_recipe_exists {A : ℝ} (hA : 0 < A) {J : Type*} [Finite J] {d : ℕ} [NeZero d]
    (z b : J → Fin d → ℝ) (hz : ∀ j i, 0 < z j i) (hb : ∀ j i, 0 < b j i) :
    Nonempty (ProfileRecipe A z b) := by
  let := Fintype.ofFinite J
  let zz : Option J × Fin d → ℝ := fun p ↦ match p.1 with
    | none => 1
    | some j => z j p.2
  let bb : Option J × Fin d → ℝ := fun p ↦ match p.1 with
    | none => 1
    | some j => b j p.2
  have hzz (p : Option J × Fin d) : 0 < zz p := by
    rcases p with ⟨j, i⟩
    cases j with
    | none => norm_num [zz]
    | some j => exact hz j i
  have hbb (p : Option J × Fin d) : 0 < bb p := by
    rcases p with ⟨j, i⟩
    cases j with
    | none => norm_num [bb]
    | some j => exact hb j i
  obtain ⟨ε, γ, hε, hγ, hbanks⟩ := positive_target_banks zz bb hzz hbb
  let v := fun j (k : Fin 2) i ↦
    if k = 0 then z j i - ε else (b j i - 1 + γ * (z j i - ε)) / γ
  have hv (j k i) : 0 < v j k i := by
    have hh := hbanks (some j, i)
    fin_cases k
    · simpa [v, zz] using sub_pos.mpr hh.1
    · simpa [v, zz, bb] using div_pos hh.2.1 hγ
  obtain ⟨q, x, hq, hx, _, _, hr, hbank⟩ := finite_family_two_kind_doses
    (by norm_num : (0 : ℝ) < 1) hA v hv
  let reward := fun j k ↦ inverseDose
    (meanFactor 1 A (if k = 0 then x else 2 * x))
    (contrastFactor 1 A q (if k = 0 then x else 2 * x)) (v j k)
  let D := 1 + ∑ p : J × Fin 2 × Fin d, |reward p.1 p.2.1 p.2.2|
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hrew (j k i) : 0 ≤ reward j k i ∧ reward j k i ≤ D := by
    refine ⟨hr j k i, ?_⟩
    have hh := Finset.single_le_sum
      (fun p (_ : p ∈ Finset.univ) ↦ abs_nonneg (reward p.1 p.2.1 p.2.2))
      (Finset.mem_univ (j, k, i))
    have ha := le_abs_self (reward j k i)
    dsimp [D]
    linarith
  refine ⟨{
    ε := ε
    γ := γ
    x := x
    q := q
    D := D
    ε_pos := hε
    γ_pos := hγ
    x_pos := hx
    q_pos := hq
    D_nonneg := hD
    target := v
    target_pos := hv
    reward := reward
    reward_bounds := hrew
    inverse := hbank
    support := ?_
    requirement := ?_ }⟩
  · intro j i
    simp only [v, ite_true]
    ring
  · intro j i
    simp only [v, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    field_simp
    ring

end
end MindFormal.A617Choice.Training.GeneralTuning
