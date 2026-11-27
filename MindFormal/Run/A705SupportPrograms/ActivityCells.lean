import MindFormal.Run.RestartedActivity

set_option linter.style.header false
set_option linter.style.longLine false

/-! The reflected activity comparison over consecutive cells of length `1/100` with rate `ν = 100`:
when every target stays in `[lo, hi]` and every activity innovation increment within a cell stays
within `β` of its value at the cell's start, the activity stays within the band's relaxation of its
entering value up to `6β`, however long the interval. No sup bound from time zero is used. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem exp_neg_one_le : Real.exp (-1) ≤ (3679 / 10000 : ℝ) := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
  nlinarith [Real.exp_one_gt_d9]

/-- The cell comparison. -/
theorem activity_cells (G : PhysicalGlobalData N n T Λ) (i : Fin N) (hν : G.data.activity.ν = 100)
    {n₀ m : ℕ} (hnm : n₀ ≤ m) {lo hi β : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ hi) (hβ : 0 ≤ β)
    (hT : ∀ r ∈ Ioc ((n₀ : ℝ) / 100) ((m : ℝ) / 100), lo ≤ G.target i r ∧ G.target i r ≤ hi)
    (hξ : ∀ k, n₀ ≤ k → k < m → ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100),
      |G.driver r.toNNReal (.inr (.inl i)) - G.driver ((k : ℝ) / 100).toNNReal (.inr (.inl i))| ≤ β)
    {t : ℝ} (ht : t ∈ Icc ((n₀ : ℝ) / 100) ((m : ℝ) / 100)) :
    G.x t i ≤ hi + max (G.x ((n₀ : ℝ) / 100) i - hi) 0 * Real.exp (-100 * (t - (n₀ : ℝ) / 100)) + 6 * β ∧
    lo - max (lo - G.x ((n₀ : ℝ) / 100) i) 0 * Real.exp (-100 * (t - (n₀ : ℝ) / 100)) - 6 * β ≤ G.x t i := by
  have he1 := exp_neg_one_le
  -- one cell
  have hcell (k : ℕ) (hk : n₀ ≤ k) (hkm : k < m) {s : ℝ} (hs : s ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100)) :
      G.x s i ≤ hi + (G.x ((k : ℝ) / 100) i - hi) * Real.exp (-100 * (s - (k : ℝ) / 100)) + 2 * β ∧
      lo + (G.x ((k : ℝ) / 100) i - lo) * Real.exp (-100 * (s - (k : ℝ) / 100)) - 2 * β ≤ G.x s i := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / 100 := by positivity
    have hn0k : ((n₀ : ℝ) / 100) ≤ (k : ℝ) / 100 := by
      have : (n₀ : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hkm' : ((k + 1 : ℝ) / 100) ≤ (m : ℝ) / 100 := by
      have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
      linarith
    have hb := G.activity_from_bounds i hk0 hs.1 (lo := lo) (hi := hi) (b := β) hlo (hlo.trans hlh) hlh hβ
      (fun r hr ↦ hT r ⟨lt_of_le_of_lt hn0k hr.1, hr.2.trans (hs.2.trans hkm')⟩)
      (fun r hr ↦ hξ k hk hkm r ⟨hr.1, hr.2.trans hs.2⟩)
    rw [hν] at hb
    change lo + (G.x ((k : ℝ) / 100) i - lo) * Real.exp (-100 * (s - (k : ℝ) / 100)) - 2 * β ≤ G.x s i ∧
      G.x s i ≤ hi + (G.x ((k : ℝ) / 100) i - hi) * Real.exp (-100 * (s - (k : ℝ) / 100)) + 2 * β at hb
    exact ⟨hb.2, hb.1⟩
  -- the cell-start excesses
  have hstart : ∀ d, n₀ + d ≤ m →
      max (G.x (((n₀ + d : ℕ) : ℝ) / 100) i - hi) 0 ≤
        max (G.x ((n₀ : ℝ) / 100) i - hi) 0 * Real.exp (-100 * ((((n₀ + d : ℕ) : ℝ) / 100) - (n₀ : ℝ) / 100)) +
          (317 / 100) * β ∧
      max (lo - G.x (((n₀ + d : ℕ) : ℝ) / 100) i) 0 ≤
        max (lo - G.x ((n₀ : ℝ) / 100) i) 0 * Real.exp (-100 * ((((n₀ + d : ℕ) : ℝ) / 100) - (n₀ : ℝ) / 100)) +
          (317 / 100) * β := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [add_zero, sub_self, mul_zero, Real.exp_zero, mul_one]
      constructor <;> linarith
    | succ d ih =>
      intro hd
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hc := hcell (n₀ + d) (by omega) (by omega) (s := ((n₀ + d + 1 : ℕ) : ℝ) / 100)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hexp : Real.exp (-100 * (((n₀ + d + 1 : ℕ) : ℝ) / 100 - ((n₀ + d : ℕ) : ℝ) / 100)) = Real.exp (-1) := by
        congr 1; push_cast; ring
      have hsplit : Real.exp (-100 * (((n₀ + (d + 1) : ℕ) : ℝ) / 100 - (n₀ : ℝ) / 100)) =
          Real.exp (-100 * (((n₀ + d : ℕ) : ℝ) / 100 - (n₀ : ℝ) / 100)) * Real.exp (-1) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp] at hc
      rw [show n₀ + (d + 1) = n₀ + d + 1 by omega] at hsplit ⊢
      rw [hsplit]
      have hep := Real.exp_pos (-1)
      have hE := Real.exp_pos (-100 * (((n₀ + d : ℕ) : ℝ) / 100 - (n₀ : ℝ) / 100))
      constructor
      · have hu := ih1
        have hmx : G.x (((n₀ + d : ℕ) : ℝ) / 100) i - hi ≤ max (G.x (((n₀ + d : ℕ) : ℝ) / 100) i - hi) 0 :=
          le_max_left _ _
        have h1 := mul_le_mul_of_nonneg_right hmx hep.le
        have h2 := mul_le_mul_of_nonneg_right hu hep.le
        have h3 := mul_le_mul_of_nonneg_left he1 (show 0 ≤ (317 / 100) * β by positivity)
        apply max_le
        · nlinarith
        · have : 0 ≤ max (G.x ((n₀ : ℝ) / 100) i - hi) 0 := le_max_right _ _
          positivity
      · have hu := ih2
        have hmx : lo - G.x (((n₀ + d : ℕ) : ℝ) / 100) i ≤ max (lo - G.x (((n₀ + d : ℕ) : ℝ) / 100) i) 0 :=
          le_max_left _ _
        have h1 := mul_le_mul_of_nonneg_right hmx hep.le
        have h2 := mul_le_mul_of_nonneg_right hu hep.le
        have h3 := mul_le_mul_of_nonneg_left he1 (show 0 ≤ (317 / 100) * β by positivity)
        apply max_le
        · nlinarith
        · have : 0 ≤ max (lo - G.x ((n₀ : ℝ) / 100) i) 0 := le_max_right _ _
          positivity
  -- the cell containing `t`
  by_cases htm : t = (m : ℝ) / 100
  · -- the right end is the start of no further cell: use the last cell or the entering point
    rcases Nat.eq_or_lt_of_le hnm with heq | hlt
    · subst heq
      have : t = (n₀ : ℝ) / 100 := htm
      subst this
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      constructor
      · have := le_max_left (G.x ((n₀ : ℝ) / 100) i - hi) 0
        linarith
      · have := le_max_left (lo - G.x ((n₀ : ℝ) / 100) i) 0
        linarith
    · obtain ⟨d, hd⟩ : ∃ d, m = n₀ + d + 1 := ⟨m - n₀ - 1, by omega⟩
      have hc := hcell (n₀ + d) (by omega) (by omega) (s := t)
        ⟨by rw [htm, hd]; push_cast; linarith, by rw [htm, hd]; push_cast; linarith⟩
      obtain ⟨s1, s2⟩ := hstart d (by omega)
      have hsplit : Real.exp (-100 * (t - (n₀ : ℝ) / 100)) =
          Real.exp (-100 * (((n₀ + d : ℕ) : ℝ) / 100 - (n₀ : ℝ) / 100)) *
            Real.exp (-100 * (t - ((n₀ + d : ℕ) : ℝ) / 100)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hEt := Real.exp_pos (-100 * (t - ((n₀ + d : ℕ) : ℝ) / 100))
      have hEt1 : Real.exp (-100 * (t - ((n₀ + d : ℕ) : ℝ) / 100)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [htm, hd]; push_cast; linarith)
      rw [hsplit]
      constructor
      · have hmx := le_max_left (G.x (((n₀ + d : ℕ) : ℝ) / 100) i - hi) 0
        have := mul_le_mul_of_nonneg_right (hmx.trans s1) hEt.le
        nlinarith [mul_le_mul_of_nonneg_right hEt1 hβ]
      · have hmx := le_max_left (lo - G.x (((n₀ + d : ℕ) : ℝ) / 100) i) 0
        have := mul_le_mul_of_nonneg_right (hmx.trans s2) hEt.le
        nlinarith [mul_le_mul_of_nonneg_right hEt1 hβ]
  · have htl : t < (m : ℝ) / 100 := lt_of_le_of_ne ht.2 htm
    let d := ⌊100 * t⌋₊ - n₀
    have hfl1 : (⌊100 * t⌋₊ : ℝ) ≤ 100 * t := Nat.floor_le (by linarith [ht.1, show (0 : ℝ) ≤ (n₀ : ℝ) / 100 by positivity])
    have hfl2 : 100 * t < ⌊100 * t⌋₊ + 1 := Nat.lt_floor_add_one _
    have hn₀fl : n₀ ≤ ⌊100 * t⌋₊ := by
      apply Nat.le_floor
      have := ht.1
      linarith
    have hflm : ⌊100 * t⌋₊ < m := by
      have : (⌊100 * t⌋₊ : ℝ) < m := by linarith
      exact_mod_cast this
    have hdk : n₀ + d = ⌊100 * t⌋₊ := by omega
    have hc := hcell (n₀ + d) (by omega) (by omega) (s := t)
      ⟨by rw [hdk]; linarith, by rw [hdk]; linarith⟩
    obtain ⟨s1, s2⟩ := hstart d (by omega)
    have hsplit : Real.exp (-100 * (t - (n₀ : ℝ) / 100)) =
        Real.exp (-100 * (((n₀ + d : ℕ) : ℝ) / 100 - (n₀ : ℝ) / 100)) *
          Real.exp (-100 * (t - ((n₀ + d : ℕ) : ℝ) / 100)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hEt := Real.exp_pos (-100 * (t - ((n₀ + d : ℕ) : ℝ) / 100))
    have hEt1 : Real.exp (-100 * (t - ((n₀ + d : ℕ) : ℝ) / 100)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [hdk]; linarith)
    rw [hsplit]
    constructor
    · have hmx := le_max_left (G.x (((n₀ + d : ℕ) : ℝ) / 100) i - hi) 0
      have := mul_le_mul_of_nonneg_right (hmx.trans s1) hEt.le
      nlinarith [mul_le_mul_of_nonneg_right hEt1 hβ]
    · have hmx := le_max_left (lo - G.x (((n₀ + d : ℕ) : ℝ) / 100) i) 0
      have := mul_le_mul_of_nonneg_right (hmx.trans s2) hEt.le
      nlinarith [mul_le_mul_of_nonneg_right hEt1 hβ]

end
end MindFormal.A705SupportPrograms
