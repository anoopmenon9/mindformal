import MindFormal.Tools.ItoExponential
set_option linter.style.header false

/-! Bounded predictable step approximants on the original common filtration. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ItoFiltration
attribute [local instance] Classical.decEq Classical.propDecidable

def clip (K x : ℝ) : ℝ := max (-K) (min K x)

theorem clip_bounds {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |clip K x| ≤ K := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq {K x : ℝ} (hx : |x| ≤ K) : clip K x = x := by
  have hh := abs_le.mp hx
  rw [clip, min_eq_right hh.2, max_eq_right hh.1]

theorem clip_error {K x y : ℝ} (hy : |y| ≤ K) : |clip K x - y| ≤ |x - y| := by
  have hh := abs_le.mp hy
  by_cases hu : x ≤ K
  · by_cases hl : -K ≤ x
    · simp only [clip, min_eq_right hu, max_eq_right hl, le_refl]
    · have hx : x < -K := lt_of_not_ge hl
      rw [clip, min_eq_right hu, max_eq_left hx.le, abs_of_nonpos (by linarith only [hh.1]),
        abs_of_nonpos (by linarith only [hx, hh.1])]
      linarith only [hx]
  · have hx : K < x := lt_of_not_ge hu
    rw [clip, min_eq_left hx.le, max_eq_right (by linarith only [hh.1, hh.2]),
      abs_of_nonneg (by linarith only [hh.2]),
      abs_of_nonneg (by linarith only [hx, hh.2])]
    linarith only [hx]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

theorem elementary_eval {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (Z : Ω → ℝ) (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (t : ℝ≥0) (ω : Ω) :
    (elementary hab hbT Z hZ hC).val t ω = if t ∈ Ioc a b then Z ω else 0 := by
  simp [elementary, SimpleProcess.apply_eq, Set.indicator_apply]

theorem exists_grid_cell {g : ℕ → ℝ≥0} {n : ℕ} {t : ℝ≥0}
    (ht : t ∈ Ioc (g 0) (g n)) : ∃ k < n, t ∈ Ioc (g k) (g (k + 1)) := by
  induction n with
  | zero => exact False.elim ((lt_irrefl (g 0)) (ht.1.trans_le ht.2))
  | succ n ih =>
    by_cases hn : t ≤ g n
    · obtain ⟨k, hk, ht⟩ := ih ⟨ht.1, hn⟩
      exact ⟨k, by omega, ht⟩
    · exact ⟨n, Nat.lt_succ_self n, lt_of_not_ge hn, ht.2⟩

theorem grid_cell_unique {g : ℕ → ℝ≥0} (hg : Monotone g) {k l : ℕ} {t : ℝ≥0}
    (hk : t ∈ Ioc (g k) (g (k + 1))) (hl : t ∈ Ioc (g l) (g (l + 1))) : k = l := by
  apply le_antisymm
  · by_contra h
    have hlt : l < k := lt_of_not_ge h
    exact (not_lt_of_ge (hl.2.trans (hg (by omega : l + 1 ≤ k)))) hk.1
  · by_contra h
    have hlt : k < l := lt_of_not_ge h
    exact (not_lt_of_ge (hk.2.trans (hg (by omega : k + 1 ≤ l)))) hl.1

def boundedGrid {T : ℝ≥0} (g : ℕ → ℝ≥0) (hg : Monotone g) (hgT : ∀ k, g k ≤ T)
    (Z : ℕ → Ω → ℝ) (hZ : ∀ k, Measurable[ℱ (g k)] (Z k))
    {K : ℝ} (hK : ∀ k ω, |Z k ω| ≤ K) (n : ℕ) : bdd ℱ T :=
  ∑ k ∈ Finset.range n, elementary (hg (Nat.le_succ k)) (hgT (k + 1)) (Z k) (hZ k) (hK k)

theorem boundedGrid_eval {T : ℝ≥0} (g : ℕ → ℝ≥0) (hg : Monotone g) (hgT : ∀ k, g k ≤ T)
    (Z : ℕ → Ω → ℝ) (hZ : ∀ k, Measurable[ℱ (g k)] (Z k))
    {K : ℝ} (hK : ∀ k ω, |Z k ω| ≤ K) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    (boundedGrid g hg hgT Z hZ hK n).val t ω =
      ∑ k ∈ Finset.range n, if t ∈ Ioc (g k) (g (k + 1)) then Z k ω else 0 := by
  induction n with
  | zero => simp [boundedGrid]
  | succ n ih =>
    rw [boundedGrid, Finset.sum_range_succ, Submodule.coe_add, SimpleProcess.coe_add]
    change (boundedGrid g hg hgT Z hZ hK n).val t ω + _ = _
    rw [ih, elementary_eval, Finset.sum_range_succ]

theorem boundedGrid_on_cell {T : ℝ≥0} (g : ℕ → ℝ≥0) (hg : Monotone g) (hgT : ∀ k, g k ≤ T)
    (Z : ℕ → Ω → ℝ) (hZ : ∀ k, Measurable[ℱ (g k)] (Z k))
    {K : ℝ} (hK : ∀ k ω, |Z k ω| ≤ K) (n : ℕ) {k : ℕ} (hk : k < n)
    {t : ℝ≥0} (ht : t ∈ Ioc (g k) (g (k + 1))) (ω : Ω) :
    (boundedGrid g hg hgT Z hZ hK n).val t ω = Z k ω := by
  rw [boundedGrid_eval, Finset.sum_eq_single k]
  · exact ite_eq_left ht
  · intro l _ hl
    exact ite_eq_right (fun h ↦ hl (grid_cell_unique hg h ht))
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr hk))

theorem boundedGrid_bound {T : ℝ≥0} (g : ℕ → ℝ≥0) (hg : Monotone g) (hgT : ∀ k, g k ≤ T)
    (Z : ℕ → Ω → ℝ) (hZ : ∀ k, Measurable[ℱ (g k)] (Z k))
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ k ω, |Z k ω| ≤ K) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    |(boundedGrid g hg hgT Z hZ hK n).val t ω| ≤ K := by
  by_cases ht : t ∈ Ioc (g 0) (g n)
  · obtain ⟨k, hk, hkt⟩ := exists_grid_cell ht
    rw [boundedGrid_on_cell g hg hgT Z hZ hK n hk hkt]
    exact hK k ω
  · rw [boundedGrid_eval]
    have hz : ∀ k ∈ Finset.range n, ¬ t ∈ Ioc (g k) (g (k + 1)) := by
      intro k hk hkt
      exact ht ⟨(hg (Nat.zero_le k)).trans_lt hkt.1,
        hkt.2.trans (hg (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))⟩
    rw [Finset.sum_eq_zero (fun k hk ↦ ite_eq_right (hz k hk)), abs_zero]
    exact hK0

end
end MindFormal.A617Settling
