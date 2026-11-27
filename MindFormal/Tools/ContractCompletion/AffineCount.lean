import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The local, finite term-count comparison. All denominators and branch
conditions are explicit; this module makes no assertion about a held actual run. -/
namespace MindFormal.ContractCount
noncomputable section
open Set

def comparison (A B d₀ d₁ P L k : ℝ) : ℝ := A+B*(d₀+k*d₁)/(P+k*L)
def intercept (A B d₀ P : ℝ) : ℝ := A*P+B*d₀
def slope (A B d₁ L : ℝ) : ℝ := A*L+B*d₁
def crossing (A B d₀ d₁ P L : ℝ) : ℝ :=
  -intercept A B d₀ P/slope A B d₁ L

theorem numerator (A B d₀ d₁ P L k : ℝ) (hp : 0 < P+k*L) :
    comparison A B d₀ d₁ P L k =
      (intercept A B d₀ P+k*slope A B d₁ L)/(P+k*L) := by
  unfold comparison intercept slope
  field_simp; ring

theorem signs (A B d₀ d₁ P L k : ℝ) (hp : 0 < P+k*L) :
    (0 < comparison A B d₀ d₁ P L k ↔ 0 < intercept A B d₀ P+k*slope A B d₁ L) ∧
    (comparison A B d₀ d₁ P L k < 0 ↔ intercept A B d₀ P+k*slope A B d₁ L < 0) ∧
    (comparison A B d₀ d₁ P L k = 0 ↔ intercept A B d₀ P+k*slope A B d₁ L = 0) := by
  rw [numerator A B d₀ d₁ P L k hp]
  exact ⟨div_pos_iff_of_pos_right hp,by rw [div_lt_iff₀ hp]; simp,
    by simp [div_eq_zero_iff,hp.ne']⟩

theorem derivative (A B d₀ d₁ P L k : ℝ) (hp : P+k*L ≠ 0) :
    HasDerivAt (comparison A B d₀ d₁ P L)
      (B*(d₁*P-L*d₀)/(P+k*L)^2) k := by
  have hn : HasDerivAt (fun x : ℝ ↦ B*(d₀+x*d₁)) (B*d₁) k :=
    by simpa using (((hasDerivAt_id k).mul_const d₁).const_add d₀).const_mul B
  have hd : HasDerivAt (fun x : ℝ ↦ P+x*L) L k :=
    by simpa using ((hasDerivAt_id k).mul_const L).const_add P
  convert (hn.div hd hp).const_add A using 1
  · rfl
  · ring

theorem increasing_crossing (A B d₀ d₁ P L k : ℝ) (hp : 0 < P+k*L)
    (hs : 0 < slope A B d₁ L) :
    (0 < comparison A B d₀ d₁ P L k ↔ crossing A B d₀ d₁ P L < k) := by
  rw [(signs A B d₀ d₁ P L k hp).1]
  unfold crossing
  rw [div_lt_iff₀ hs]
  constructor <;> intro h <;> nlinarith

theorem decreasing_crossing (A B d₀ d₁ P L k : ℝ) (hp : 0 < P+k*L)
    (hs : slope A B d₁ L < 0) :
    (0 < comparison A B d₀ d₁ P L k ↔ k < crossing A B d₀ d₁ P L) := by
  rw [(signs A B d₀ d₁ P L k hp).1]
  unfold crossing
  rw [lt_div_iff_of_neg hs]
  constructor <;> intro h <;> nlinarith

theorem tie (A B d₀ d₁ P L k : ℝ) (hp : 0 < P+k*L)
    (hs : slope A B d₁ L ≠ 0) :
    (comparison A B d₀ d₁ P L k = 0 ↔ k = crossing A B d₀ d₁ P L) := by
  rw [(signs A B d₀ d₁ P L k hp).2.2]
  unfold crossing
  rw [eq_div_iff hs]
  constructor <;> intro h <;> linarith

theorem zero_slope (A B d₀ d₁ P L k : ℝ) (hp : 0 < P+k*L)
    (hs : slope A B d₁ L = 0) :
    (0 < comparison A B d₀ d₁ P L k ↔ 0 < intercept A B d₀ P) ∧
    (comparison A B d₀ d₁ P L k = 0 ↔ intercept A B d₀ P = 0) := by
  constructor
  · simpa [hs] using (signs A B d₀ d₁ P L k hp).1
  · simpa [hs] using (signs A B d₀ d₁ P L k hp).2.2

/-- Exact integer cutoff, including nonintegral and negative crossings. -/
theorem integer_crossing (A B d₀ d₁ P L : ℝ) (k cap : ℕ) (_hk : k ≤ cap)
    (hp : 0 < P+(k:ℝ)*L) (hs : 0 < slope A B d₁ L) :
    (k ≤ cap ∧ 0 < comparison A B d₀ d₁ P L k ↔
      k ≤ cap ∧ ⌊crossing A B d₀ d₁ P L⌋ < (k:ℤ)) := by
  rw [increasing_crossing A B d₀ d₁ P L k hp hs]
  exact and_congr_right (fun _ ↦ (Int.floor_lt (a := crossing A B d₀ d₁ P L)
    (z := (k:ℤ))).symm)

theorem tested_crossing (A B d₀ d₁ P L lo hi : ℝ)
    (hp : ∀ k ∈ Icc lo hi, 0 < P+k*L) (hs : slope A B d₁ L ≠ 0) :
    (∃ k ∈ Icc lo hi, comparison A B d₀ d₁ P L k = 0) ↔
      crossing A B d₀ d₁ P L ∈ Icc lo hi := by
  constructor
  · rintro ⟨k,hk,hz⟩
    rwa [← (tie A B d₀ d₁ P L k (hp k hk) hs).mp hz]
  · intro hk
    exact ⟨_,hk,(tie A B d₀ d₁ P L _ (hp _ hk) hs).mpr rfl⟩

/-- Separate positive, singly clipped, and doubly clipped target branches. -/
theorem clipped (a d P g : ℝ) (_hp : 0 < P) :
    (g ≤ a/P → g ≤ d/P → max (a/P-g) 0-max (d/P-g) 0 = (a-d)/P) ∧
    (g ≤ a/P → d/P ≤ g → max (a/P-g) 0-max (d/P-g) 0 = a/P-g) ∧
    (a/P ≤ g → g ≤ d/P → max (a/P-g) 0-max (d/P-g) 0 = -(d/P-g)) ∧
    (a/P ≤ g → d/P ≤ g → max (a/P-g) 0-max (d/P-g) 0 = 0) := by
  constructor
  · intro ha hd
    rw [max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr hd)]
    ring
  constructor
  · intro ha hd
    rw [max_eq_left (sub_nonneg.mpr ha),max_eq_right (sub_nonpos.mpr hd),sub_zero]
  constructor
  · intro ha hd
    rw [max_eq_right (sub_nonpos.mpr ha),max_eq_left (sub_nonneg.mpr hd),zero_sub]
  · intro ha hd
    rw [max_eq_right (sub_nonpos.mpr ha),max_eq_right (sub_nonpos.mpr hd),sub_self]

end
end MindFormal.ContractCount
