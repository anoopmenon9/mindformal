import MindFormal.Example.A640Arithmetic.HistoryQueryFields

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem control_raw (x : Fin 8 → ℝ) : queryRaw false x=
    ![11,11,1+20*x 1,3+200*x 0-100*x 2,7+100*x 2,57-200*x 0-150*x 1,0,0] := by
  funext i
  fin_cases i <;> norm_num [queryRaw,postLinks,links,teachingSlope,checkingLinks,checkingCoreInput,Fin.sum_univ_succ] <;> ring

theorem control_pool (x : Fin 8 → ℝ) : pool 10 (queryRaw false x)=100-130*x 1 := by
  rw [control_raw]
  norm_num [pool,Fin.sum_univ_succ]
  ring

structure ControlBox (x : Fin 8 → ℝ) : Prop where
  nonnegative : 0 ≤ x
  p_lower : 1/10-1/1000000 ≤ x 0
  p_upper : x 0 ≤ 13/100+1/1000000
  h_upper : x 1 ≤ 13/100+1/1000000
  c_upper : x 2 ≤ 17/500+1/1000000

namespace ControlBox
variable {x : Fin 8 → ℝ} (C : ControlBox x)
include C

theorem raw_bounds (i : Fin 8) : queryRaw false x i∈Icc (0:ℝ) 100 := by
  rw [control_raw]
  have h0 : 0 ≤ x 0 := C.nonnegative 0
  have h1 : 0 ≤ x 1 := C.nonnegative 1
  have h2 : 0 ≤ x 2 := C.nonnegative 2
  fin_cases i <;> norm_num <;> constructor <;>
    linarith [C.p_lower,C.p_upper,C.h_upper,C.c_upper]

theorem pool_bounds : pool 10 (queryRaw false x)∈Icc (8309987/100000:ℝ) 100 := by
  rw [control_pool]
  have hn : 0 ≤ x 1 := C.nonnegative 1
  constructor <;> linarith [hn,C.h_upper]

theorem z_raw : 11 < queryRaw false x 5 := by
  rw [control_raw]
  norm_num
  linarith [C.p_upper,C.h_upper]

/-- Strict inward margins for the separate, genuinely unbalanced control.
The p/h denominator is 100-130 x_h, rather than the balanced value 100. -/
theorem targets :
    (1/10 ≤ normalizedTarget 10 (1/100) (queryRaw false x) 0 ∧
      normalizedTarget 10 (1/100) (queryRaw false x) 0 ≤ 123/1000) ∧
    normalizedTarget 10 (1/100) (queryRaw false x) 1 ≤ 123/1000 ∧
    normalizedTarget 10 (1/100) (queryRaw false x) 2 ≤ 1667/50000 ∧
    normalizedTarget 10 (1/100) (queryRaw false x) 4 ≤ 11517/100000 ∧
    9299/50000 ≤ normalizedTarget 10 (1/100) (queryRaw false x) 3 := by
  let P := pool 10 (queryRaw false x)
  have hP := C.pool_bounds
  have hP0 : 0 < P := by dsimp only [P];linarith [hP.1]
  have h11 : 11/P-1/100 ≤ 123/1000 := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hP0).mpr
    dsimp only [P]
    linarith [hP.1]
  have h10 : 1/10 ≤ 11/P-1/100 := by
    apply (le_sub_iff_add_le).mpr
    apply (le_div_iff₀ hP0).mpr
    dsimp only [P]
    linarith [hP.2]
  have hc : (1+20*x 1)/P-1/100 ≤ 1667/50000 := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hP0).mpr
    dsimp only [P]
    linarith [hP.1,C.h_upper]
  have hd : (7+100*x 2)/P-1/100 ≤ 11517/100000 := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hP0).mpr
    dsimp only [P]
    linarith [hP.1,C.c_upper]
  have hl : 9299/50000 ≤ (3+200*x 0-100*x 2)/P-1/100 := by
    apply (le_sub_iff_add_le).mpr
    apply (le_div_iff₀ hP0).mpr
    dsimp only [P]
    linarith [hP.2,C.p_lower,C.c_upper]
  change (1/10 ≤ max (queryRaw false x 0/P-1/100) 0 ∧
      max (queryRaw false x 0/P-1/100) 0 ≤ 123/1000) ∧
    max (queryRaw false x 1/P-1/100) 0 ≤ 123/1000 ∧
    max (queryRaw false x 2/P-1/100) 0 ≤ 1667/50000 ∧
    max (queryRaw false x 4/P-1/100) 0 ≤ 11517/100000 ∧
    9299/50000 ≤ max (queryRaw false x 3/P-1/100) 0
  rw [control_raw]
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Fin.reduceFinMk]
  exact ⟨⟨h10.trans (le_max_left _ _),max_le h11 (by norm_num)⟩,
    max_le h11 (by norm_num),max_le hc (by norm_num),max_le hd (by norm_num),hl.trans (le_max_left _ _)⟩

end ControlBox
end
end MindFormal.A640Arithmetic.History
