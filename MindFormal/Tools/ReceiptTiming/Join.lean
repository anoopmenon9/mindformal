import MindFormal.Tools.ReceiptTiming.LinearSystem

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.propDecidable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def join (A : ℝ) (x y : ℝ → E) (t : ℝ) : E :=
  if t ≤ A then x t else y (t-A)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem join_continuous {A : ℝ} {x y : ℝ → E}
    (hx : Continuous x) (hy : Continuous y) (he : x A=y 0) :
    Continuous (join A x y) := by
  exact hx.if_le (hy.comp (continuous_id.sub continuous_const))
    continuous_id continuous_const (by intro t ht; subst t; simpa using he)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem join_integrable {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f g : ℝ → E) (hf : IntervalIntegrable f volume 0 A)
    (hg : IntervalIntegrable g volume 0 B) :
    IntervalIntegrable (join A f g) volume 0 (A+B) := by
  have hleft : IntervalIntegrable (join A f g) volume 0 A := by
    apply hf.congr
    intro t ht
    rw [uIoc_of_le hA] at ht
    simp only [join,ite_eq_left ht.2]
  have hright : IntervalIntegrable (join A f g) volume A (A+B) := by
    have hi : IntervalIntegrable (fun t ↦ g (t-A)) volume A (A+B) := by
      simpa only [zero_add,add_comm B A] using hg.comp_sub_right A
    apply hi.congr
    intro t ht
    rw [uIoc_of_le (by linarith : A ≤ A+B)] at ht
    simp only [join,ite_eq_right (not_le.mpr ht.1)]
  exact hleft.trans hright

omit [CompleteSpace E] in
/-- Successive integral-equation blocks are joined at their actual endpoint.
The value at the boundary is preserved; it is never assigned a new state. -/
theorem join_equation {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (x y f g : ℝ → E) (hf : IntervalIntegrable f volume 0 A)
    (hg : IntervalIntegrable g volume 0 B) (he : x A=y 0)
    (hx : ∀ t ∈ Icc 0 A,x t=x 0+∫ s in (0:ℝ)..t,f s)
    (hy : ∀ t ∈ Icc 0 B,y t=y 0+∫ s in (0:ℝ)..t,g s) :
    ∀ t ∈ Icc 0 (A+B),join A x y t=x 0+∫ s in (0:ℝ)..t,join A f g s := by
  have hfi := join_integrable hA hB f g hf hg
  intro t ht
  by_cases htA : t ≤ A
  · rw [join,ite_eq_left htA,hx t ⟨ht.1,htA⟩]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro s hs
    simp only [join,ite_eq_left (hs.2.le.trans htA)]
  · have hAt : A ≤ t := (not_le.mp htA).le
    have hi₁ : IntervalIntegrable (join A f g) volume 0 A :=
      hfi.mono_set (by
        rw [uIcc_of_le hA,uIcc_of_le (add_nonneg hA hB)]
        exact Icc_subset_Icc le_rfl (by linarith))
    have hi₂ : IntervalIntegrable (join A f g) volume A t :=
      hfi.mono_set (by
        rw [uIcc_of_le hAt,uIcc_of_le (add_nonneg hA hB)]
        exact Icc_subset_Icc hA ht.2)
    have hleft : (∫ s in (0:ℝ)..A,join A f g s)=∫ s in (0:ℝ)..A,f s := by
      apply intervalIntegral.integral_congr_Ioo_of_le hA
      intro s hs
      simp only [join,ite_eq_left hs.2.le]
    have hright : (∫ s in A..t,join A f g s)=∫ s in (0:ℝ)..(t-A),g s := by
      calc
        _ = ∫ s in A..t,g (s-A) := by
          apply intervalIntegral.integral_congr_Ioo_of_le hAt
          intro s hs
          simp only [join,ite_eq_right (not_le.mpr hs.1)]
        _ = _ := by rw [intervalIntegral.integral_comp_sub_right]; simp
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,hleft,hright,
      join,ite_eq_right htA,hy (t-A) ⟨by linarith,by linarith [ht.2]⟩,← he,hx A ⟨hA,le_rfl⟩]
    abel

end
end MindFormal.ReceiptTiming
