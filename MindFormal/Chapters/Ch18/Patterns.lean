import MindFormal.Chapters.Ch18.TippingExample
set_option linter.style.header false

namespace MindFormal.ReadPatterns
noncomputable section
open Set
open LoadRegions

/-- KM1.1 labels four already declared test regions. It adds no run read;
an unavailable test must not be supplied as the empty region. -/
def pattern {Z : Type*} (regions : Fin 4 → Set Z) (z : Z) : Fin 4 → Bool := by
  classical
  exact fun j ↦ decide (z ∈ regions j)

/-- The cell intersects each positive region and each negative complement. -/
def cell {Z : Type*} (regions : Fin 4 → Set Z) (b : Fin 4 → Bool) : Set Z :=
  ⋂ j, if b j then regions j else (regions j)ᶜ

/-- KM1.1: the intersection is exactly the fibre of the pattern map. -/
theorem cell_iff {Z : Type*} (regions : Fin 4 → Set Z) (b : Fin 4 → Bool) (z : Z) :
    z ∈ cell regions b ↔ pattern regions z = b := by
  classical
  simp only [cell, mem_iInter, funext_iff, pattern]
  apply forall_congr'
  intro j
  cases b j <;> simp

/-- A pattern occurs in the declared family exactly when its cell is nonempty. -/
theorem occurs_iff {Z : Type*} (regions : Fin 4 → Set Z) (b : Fin 4 → Bool) :
    (∃ z, pattern regions z = b) ↔ (cell regions b).Nonempty := by
  simp only [Set.Nonempty, cell_iff]

/-- KM1.2's three residuals, with all supports, units and payoffs held fixed. -/
def logicResidual (α P : ℝ) : ℝ := rise 1 3 * (7 / (20 * P) - 1 / 10) - α
def probabilityResidual (P : ℝ) : ℝ := rise 1 3 * (13 / (5 * P) - 1 / 5) - 2 * rise 1 3 / 3
def utilityResidual (P δ : ℝ) : ℝ := (P - 4) / 100 + 3 * δ / 5
def need (δ : ℝ) : Fin 2 → ℝ := ![1 / 5 + δ, 1 / 10 + δ]

/-- An explicit open neighbourhood of KM1.3, including a positive full pool
floor P - 59/20. Its bounds are independent of the requested bits. -/
def neighbourhood (α P δ : ℝ) : Prop :=
  (0 < α ∧ α < 1 / 50) ∧ (299 / 100 < P ∧ P < 301 / 100) ∧ (0 < δ ∧ δ < 1 / 50)

/-- The comparison's horizon factor has strict rational bounds. -/
theorem horizon_bounds : (9 / 10 : ℝ) < rise 1 3 ∧ rise 1 3 < 1 := by
  have he : rise 1 3 = 1 - Real.exp (-3) := by norm_num [rise]
  obtain ⟨_, hu⟩ := example_decay
  constructor
  · rw [he]
    linarith
  · exact (rise_bounds (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3)).2

/-- Every point of the displayed neighbourhood has a positive floor, three
positive targets, positive requirements and both deadlines strictly met. -/
theorem neighbourhood_holds {α P δ : ℝ} (h : neighbourhood α P δ) :
    0 < P ∧ 0 < P - 59 / 20 ∧ 0 < (7 / 20 : ℝ) / P - 1 / 10 ∧
    (∀ j, 0 < max (exampleSupport j / P - 1 / 10) 0) ∧
    (∀ j, 0 < need δ j) ∧
    (∀ j, need δ j < activity (1 / 10) P (rise 1 3) (exampleSupport j)) := by
  rcases h with ⟨_, ⟨hPl, hPu⟩, ⟨hδl, hδu⟩⟩
  have hP : 0 < P := by linarith
  have hh := horizon_bounds.1
  have hT : ∀ j, (![2 / 5, 1 / 5] : Fin 2 → ℝ) j < exampleSupport j / P - 1 / 10 := by
    intro j
    fin_cases j
    · change (2 / 5 : ℝ) < (8 / 5 : ℝ) / P - 1 / 10
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hP]
      linarith
    · change (1 / 5 : ℝ) < 1 / P - 1 / 10
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hP]
      linarith
  have ht : ∀ j, 0 < exampleSupport j / P - 1 / 10 := by
    intro j
    have hj := hT j
    fin_cases j <;> norm_num at hj ⊢ <;> linarith
  refine ⟨hP, by linarith, ?_, fun j ↦ (ht j).trans_le (le_max_left _ _), ?_, ?_⟩
  · rw [sub_pos, lt_div_iff₀ hP]
    linarith
  · intro j
    fin_cases j <;> norm_num [need] <;> linarith
  · intro j
    rw [activity, max_eq_left (ht j).le]
    have hm := mul_lt_mul_of_pos_left (hT j) (show 0 < rise 1 3 by linarith)
    fin_cases j <;> norm_num [need] at hm ⊢ <;> linarith

/-- The conclusion's actual held activity passes its bar exactly at F_L ≥ 0. -/
theorem logic_iff {α P δ : ℝ} (h : neighbourhood α P δ) :
    α ≤ activity (1 / 10) P (rise 1 3) (7 / 20) ↔ 0 ≤ logicResidual α P := by
  have ht := (neighbourhood_holds h).2.2.1
  rw [activity, max_eq_left ht.le]
  unfold logicResidual
  have he : (7 / 20 : ℝ) / P = 7 / (20 * P) := by ring
  rw [he]
  constructor <;> intro hle <;> linarith

/-- The probability residual is zero exactly on the fixed calibration plane. -/
theorem probability_zero_iff {P : ℝ} (hP : 0 < P) : probabilityResidual P = 0 ↔ P = 3 := by
  have hh : rise 1 3 ≠ 0 := ne_of_gt (lt_trans (by norm_num) horizon_bounds.1)
  have he : probabilityResidual P = rise 1 3 * 13 * (3 - P) / (15 * P) := by
    unfold probabilityResidual
    field_simp
    ring
  rw [he, div_eq_zero_iff, or_iff_left (mul_ne_zero (by norm_num) hP.ne'),
    mul_eq_zero, or_iff_right (mul_ne_zero hh (by norm_num)), sub_eq_zero]
  exact eq_comm

/-- KM1.2's probability bit is exactly calibration of both original atom reads. -/
theorem calibration_iff {P : ℝ} (hP : 0 < P) :
    (activity (1 / 10) P (rise 1 3) (8 / 5) / (2 * rise 1 3 / 3) = (13 / 20 : ℝ) ∧
      activity (1 / 10) P (rise 1 3) 1 / (2 * rise 1 3 / 3) = (7 / 20 : ℝ)) ↔
      probabilityResidual P = 0 := (example_calibration hP).trans (probability_zero_iff hP).symm

/-- The utility residual is the original pair margin, including the common
requirement increment and the fixed priority of port zero. -/
theorem utility_margin (P δ : ℝ) :
    raceMargin (1 / 10) P (8 / 5) 1 (need δ 0) (need δ 1) = utilityResidual P δ := by
  unfold raceMargin need utilityResidual
  norm_num
  ring

/-- At KM1.3 all three residuals vanish, both original passage times equal
log 2, the deadline is met, and the centre lies in the explicit neighbourhood. -/
theorem centre :
    neighbourhood (rise 1 3 / 60) 3 (1 / 60) ∧
    logicResidual (rise 1 3 / 60) 3 = 0 ∧ probabilityResidual 3 = 0 ∧
    utilityResidual 3 (1 / 60) = 0 ∧
    (∀ j, passageTime 1 (max (exampleSupport j / 3 - 1 / 10) 0) 0 (need (1 / 60) j) =
      Real.log 2) ∧ Real.log 2 < 3 := by
  have hh := horizon_bounds
  refine ⟨?_, ?_, (probability_zero_iff (by norm_num)).2 rfl, ?_, ?_, ?_⟩
  · unfold neighbourhood
    constructor
    · constructor <;> linarith
    · norm_num
  · unfold logicResidual
    ring
  · norm_num [utilityResidual]
  · intro j
    fin_cases j <;> norm_num [passageTime, exampleSupport, need]
  · have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith

end
end MindFormal.ReadPatterns
