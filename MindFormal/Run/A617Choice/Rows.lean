import MindFormal.Run.A617Choice.Finite

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Calibration of an existing learned row. The complement includes the
diagonal, every context and every unselected code; it is not discarded. -/
structure RowCalibration {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ)
    (i : C) (codes : Finset C) (χ γ I₀ : ℝ) (weight value : C → ℝ) where
  unit_pos : 0 < χ
  activity : ∀ j ∈ codes, mindActivity s j = χ * weight j
  relation : ∀ j ∈ codes, mindRelation s i j = γ * value j / χ
  remainder : d.drive (u i) (q i) (mindValue s i) + d.residue (mindTrace s i) +
    ∑ j ∈ codesᶜ, mindRelation s i j * mindActivity s j = I₀

theorem RowCalibration.raw {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]
    {d : MindDriftData C n T Λ} {u q : C → ℝ} {s : MindState C n T Λ}
    {i : C} {codes : Finset C} {χ γ I₀ : ℝ} {weight value : C → ℝ}
    (D : RowCalibration d u q s i codes χ γ I₀ weight value) :
    rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i =
        I₀ + γ * ∑ j ∈ codes, weight j * value j := by
  classical
  have hc : (∑ j ∈ codes, mindRelation s i j * mindActivity s j) =
      γ * ∑ j ∈ codes, weight j * value j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [D.activity j hj, D.relation j hj]
    field_simp [ne_of_gt D.unit_pos]
  have hs := Finset.sum_add_sum_compl codes
    (fun j ↦ mindRelation s i j * mindActivity s j)
  unfold rawInput
  rw [ ← hs, hc]
  linarith [D.remainder]

/-- The general increasing-transform branch of DW5.2. Both rows use the
same actual full pool. Positivity of their active shares places their raw
inputs in the domain of the declared strict transform order. -/
theorem RowCalibration.target_order {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype Λ]
    {d : MindDriftData C n T Λ} {u q : C → ℝ} {s : MindState C n T Λ}
    {i j : C} {ci cj : Finset C} {χ γ I₀ : ℝ} {wi vi wj vj : C → ℝ}
    (Di : RowCalibration d u q s i ci χ γ I₀ wi vi)
    (Dj : RowCalibration d u q s j cj χ γ I₀ wj vj)
    (hγ : 0 < γ)
    (hi : 0 ≤ assembledInputs d u q s i / pool d.activity.σ (assembledInputs d u q s) -
      d.activity.g)
    (hj : 0 ≤ assembledInputs d u q s j / pool d.activity.σ (assembledInputs d u q s) -
      d.activity.g)
    (hs : (∑ k ∈ cj, wj k * vj k) < ∑ k ∈ ci, wi k * vi k) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) j <
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i := by
  let raw := rawInput (fun k ↦ d.drive (u k) (q k) (mindValue s k))
    (fun k ↦ d.residue (mindTrace s k)) (mindRelation s) (mindActivity s)
  have hp := pool_pos d.activity.σ (assembledInputs d u q s) d.activity.σ_pos
    (fun k ↦ d.transform.nonneg _)
  have positive (k) (ha : 0 ≤ assembledInputs d u q s k /
      pool d.activity.σ (assembledInputs d u q s) - d.activity.g) : 0 < raw k := by
    by_contra hn
    have hz : assembledInputs d u q s k = 0 :=
      d.transform.zero_of_nonpos _ (le_of_not_gt hn)
    rw [hz, zero_div] at ha
    linarith [d.activity.g_pos]
  have hr : raw j < raw i := by
    dsimp only [raw]
    rw [Di.raw, Dj.raw]
    nlinarith
  have hz : assembledInputs d u q s j < assembledInputs d u q s i :=
    d.transform.increasing (positive j hj) (positive i hi) hr
  dsimp only [normalizedTarget]
  rw [max_eq_left hj, max_eq_left hi]
  exact sub_lt_sub_right ((div_lt_div_iff_of_pos_right hp).mpr hz) _

end
end MindFormal.A617Choice
