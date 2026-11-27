import MindFormal.Example.PageReductions.Calendar
import MindFormal.Example.PageReductions.FadingWord
set_option linter.style.header false

/-! The original A3/A4 sensory calendars and their computed targets. -/
namespace MindFormal.PageReductions.Fading
noncomputable section
open Set Page
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def wordStart {n : ℕ} (h : ℝ) (j : Fin n) : ℝ := ((n:ℝ)-1-j.val)*h
def wordEnd {n : ℕ} (h : ℝ) (j : Fin n) : ℝ := ((n:ℝ)-j.val)*h

theorem word_order {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (j : Fin n) :
    wordStart h j ≤ wordEnd h j := by unfold wordStart wordEnd; linarith

theorem wordStart_nonneg {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (j : Fin n) :
    0 ≤ wordStart h j := by
  have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  exact mul_nonneg (by linarith) hh

theorem word_disjoint {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Pairwise fun j k : Fin n ↦ Disjoint (Ioc (wordStart h j) (wordEnd h j))
      (Ioc (wordStart h k) (wordEnd h k)) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  intro t hj hk
  have hv : j.val ≠ k.val := fun he ↦ hjk (Fin.ext he)
  rcases hj with ⟨hj1,hj2⟩
  rcases hk with ⟨hk1,hk2⟩
  simp only [wordStart, wordEnd] at hj1 hj2 hk1 hk2
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · have hv' : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast hlt
    have hp := mul_le_mul_of_nonneg_right hv' hh.le
    nlinarith
  · have hv' : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast hlt
    have hp := mul_le_mul_of_nonneg_right hv' hh.le
    nlinarith

theorem word_display {n N : ℕ} (h : ℝ) (v : Fin n → Fin N → ℝ) (t : ℝ) (i : Fin N) :
    stepSignal (pulseCut (wordStart h) (wordEnd h)) (pulseJump v) t i =
      wordSignal n h (fun j ↦ v j i) t := by
  simp only [stepSignal, Fintype.sum_prod_type, Fintype.sum_bool,
    pulseCut, pulseJump, Bool.false_eq_true, ↓reduceIte, wordSignal, wordStart, wordEnd]
  apply Finset.sum_congr rfl
  intro j _
  simp only [stepJump]
  split_ifs <;> ring

def membershipInput {N : ℕ} (U : ℝ) (c : Fin N) (i : Fin N) : ℝ :=
  if i = c then U else 0

theorem membership_target {N : ℕ} {σ g U : ℝ} (hg : 0 ≤ g)
    (ha : 0 < U / (σ + U) - g) (c i : Fin N) :
    normalizedTarget σ g (membershipInput U c) i =
      if i = c then U/(σ+U)-g else 0 := by
  have hsum : ∑ j, membershipInput U c j = U := by simp [membershipInput]
  unfold normalizedTarget pool
  rw [hsum]
  by_cases hi : i = c
  · simp [membershipInput, hi, max_eq_left ha.le]
  · simp [membershipInput, hi, max_eq_right (neg_nonpos.mpr hg)]

def digitInput (d : Fin 3) (i : Fin 2) : ℝ :=
  if d = 0 then 0 else if i = 0 then (d.val+1)/5 else (4-d.val)/5

theorem digit_input_bounds (d : Fin 3) (i : Fin 2) :
    0 ≤ digitInput d i ∧ digitInput d i ≤ 3/5 := by
  fin_cases d <;> fin_cases i <;> norm_num [digitInput]

/-- Original A4: (3/5,2/5), its reversal, and a blank give digits 2,1,0
in the first trace at σ=1 and g=1/10. -/
theorem digit_target (d : Fin 3) :
    normalizedTarget 1 (1/10) (digitInput d) 0 = (d.val:ℝ)/10 := by
  fin_cases d <;> norm_num [normalizedTarget, pool, digitInput, Fin.sum_univ_two]

end
end MindFormal.PageReductions.Fading
