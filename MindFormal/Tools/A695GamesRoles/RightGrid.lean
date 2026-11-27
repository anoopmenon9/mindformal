import MindFormal.Tools.ItoStopping

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

def closedGridCount (h : ℝ≥0) (m : ℕ) (x : WithTop ℝ≥0) : ℕ :=
  ((Finset.range m).filter fun k : ℕ ↦ (((k : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) ≤ x).card

/-- **The telescoping sum along a grid cut by a time `x`**, with where it stops: the sum of the
increments of `g` over the grid steps that start at or before `x` is `g` at the grid time following `x`
(or the last grid time) minus `g 0`; and that grid time is within one step of `x`. -/
theorem sum_closed_grid_telescope (g : ℝ≥0 → ℝ) (x : WithTop ℝ≥0) (h : ℝ≥0) (m : ℕ) :
    (∑ k ∈ Finset.range m, if (((k : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) ≤ x
        then g (((k : ℝ≥0) + 1) * h) - g ((k : ℝ≥0) * h) else 0)
      = g ((closedGridCount h m x : ℝ≥0) * h) - g 0 ∧
    closedGridCount h m x ≤ m ∧
    (x < (((closedGridCount h m x : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) ∨ closedGridCount h m x = m) ∧
    (closedGridCount h m x = 0 ∨ ((((closedGridCount h m x - 1 : ℕ) : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) ≤ x) := by
  induction m with
  | zero => simp [closedGridCount]
  | succ m ih =>
    obtain ⟨hsum, hle, hor, hlast⟩ := ih
    have hcard : closedGridCount h (m + 1) x = closedGridCount h m x
        + if (((m : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) ≤ x then 1 else 0 := by
      simp only [closedGridCount, Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [Finset.sum_range_succ, hsum]
    by_cases hm : (((m : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) ≤ x
    · have hc : closedGridCount h m x = m := by
        rcases hor with hx | hx
        · have hmul : (closedGridCount h m x : ℝ≥0) * h ≤ (m : ℝ≥0) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hle) zero_le
          exact absurd (hx.trans_le (WithTop.coe_le_coe.mpr hmul)) (not_lt.mpr hm)
        · exact hx
      have hc' : closedGridCount h (m + 1) x = m + 1 := by simp only [hcard, hc, hm, ↓reduceIte]
      rw [hc', hc, ite_eq_left hm]
      refine ⟨?_, le_rfl, Or.inr rfl, Or.inr ?_⟩
      · push_cast; ring
      · simpa using hm
    · have hc' : closedGridCount h (m + 1) x = closedGridCount h m x := by
        simp only [hcard, hm, ↓reduceIte, add_zero]
      rw [hc', ite_eq_right hm, add_zero]
      refine ⟨rfl, hle.trans (Nat.le_succ m), ?_, hlast⟩
      rcases hor with hx | hx
      · exact Or.inl hx
      · exact Or.inl (by rw [hx]; exact lt_of_not_ge hm)

/-- On the grid of `[0,T]` with `n + 1` steps, the grid time following `x` (or `T`) is within one
step of `x ∧ T`. -/
theorem dist_closedGridCount_le (T : ℝ≥0) (x : WithTop ℝ≥0) (n : ℕ) :
    dist ((closedGridCount (T / (n + 1)) (n + 1) x : ℝ≥0) * (T / (n + 1))) (min x T).untopA
      ≤ ((T / (n + 1) : ℝ≥0) : ℝ) := by
  generalize hh : T / (n + 1) = h
  have hT : ((n + 1 : ℕ) : ℝ≥0) * h = T := by
    rw [← hh]; push_cast; exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨-, hle, hor, hlast⟩ := sum_closed_grid_telescope (fun _ ↦ 0) x h (n + 1)
  generalize hc : closedGridCount h (n + 1) x = c at hle hor hlast ⊢
  have hTr : ((n + 1 : ℕ) : ℝ) * h = T := by exact_mod_cast hT
  have hpT : (c : ℝ) * h ≤ T := by
    rw [← hTr]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (NNReal.coe_nonneg h)
  rw [NNReal.dist_eq, NNReal.coe_mul, NNReal.coe_natCast]
  induction x using WithTop.recTopCoe with
  | top =>
    have hc' : c = n + 1 := hor.resolve_left (fun hx ↦ not_top_lt hx)
    rw [show (min (⊤ : WithTop ℝ≥0) T).untopA = T from rfl, hc', hTr, sub_self, abs_zero]
    exact NNReal.coe_nonneg h
  | coe r =>
    rw [show (min (r : WithTop ℝ≥0) T).untopA = min r T by rw [← WithTop.coe_min]; rfl]
    have hlast' : c = 0 ∨ ((c : ℝ) - 1) * h ≤ r := by
      rcases hlast with h0 | h0
      · exact Or.inl h0
      · by_cases hc0 : c = 0
        · exact Or.inl hc0
        · right
          have h1 : (((c - 1 : ℕ) : ℝ≥0) * h : ℝ≥0) ≤ r := WithTop.coe_le_coe.mp h0
          have h2 : (((c - 1 : ℕ) : ℝ≥0) * h : ℝ) ≤ r := by exact_mod_cast h1
          rwa [NNReal.coe_natCast, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc0),
            Nat.cast_one] at h2
    have hh0 : (0 : ℝ) ≤ h := NNReal.coe_nonneg h
    have hr0 : (0 : ℝ) ≤ r := NNReal.coe_nonneg r
    rcases hor with hx | hx
    · have hrx : (r : ℝ) ≤ c * h := by
        have := (WithTop.coe_lt_coe.mp hx).le
        exact_mod_cast this
      have hrT : r ≤ T := by
        have : (r : ℝ) ≤ T := hrx.trans hpT
        exact_mod_cast this
      rw [min_eq_left hrT, abs_le]
      rcases hlast' with h0 | h0
      · rw [h0] at hrx ⊢
        push_cast at hrx ⊢
        constructor <;> linarith
      · constructor <;> nlinarith
    · rw [hx] at hpT hlast' ⊢
      push_cast at hpT hlast' ⊢
      rcases le_total T r with hTr' | hrT'
      · rw [min_eq_right (show (T : ℝ) ≤ r by exact_mod_cast hTr'), abs_le]
        constructor <;> linarith
      · have hrT'' : (r : ℝ) ≤ T := by exact_mod_cast hrT'
        rw [min_eq_left hrT'', abs_le]
        rcases hlast' with h0 | h0
        · exact h0.elim
        · constructor <;> nlinarith

/-- On the grid of `[0,T]` with `n + 1` steps, the grid time following `x` tends to `x ∧ T`. -/
theorem tendsto_closedGridCount (T : ℝ≥0) (x : WithTop ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (closedGridCount (T / (n + 1)) (n + 1) x : ℝ≥0) * (T / (n + 1))) atTop
      (𝓝 (min x T).untopA) := by
  have hstep : Tendsto (fun n : ℕ ↦ ((T / (n + 1) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_closedGridCount_le T x n) hstep)


end
end MindFormal.A695GamesRoles
