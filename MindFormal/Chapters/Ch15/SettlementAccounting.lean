import MindFormal.Chapters.Ch15.EventError
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- IX2.1 keeps agreement selection in the denominator. -/
theorem settlement_accounting {P : ℕ} (price : Fin P → ℝ) (q : Bool → Fin P → ℝ)
    (positive : ∀ arm, 0 < ∑ j, q arm j) :
    let G := fun arm ↦ ∑ j, q arm j
    let m := fun arm ↦ (∑ j, price j*q arm j)/G arm
    m true-m false=(∑ j, (price j-m false)*(q true j-q false j))/G true := by
  dsimp only
  have h0 := (positive false).ne'
  have h1 := (positive true).ne'
  simp_rw [mul_sub,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  field_simp
  ring

/-- A finite native mark error yields a conditional price error. Failure may
change agreement and may select arbitrary represented prices. -/
theorem settlement_mean_error {P : ℕ} (price q qr : Fin P → ℝ) (ε : ℝ)
    (error : ∀ j, |q j-qr j| ≤ ε)
    (positive : (P:ℝ)*ε < ∑ j, qr j) :
    let G := ∑ j, q j
    let Gr := ∑ j, qr j
    let mr := (∑ j,price j*qr j)/Gr
    0 < G ∧ |(∑ j,price j*q j)/G-mr| ≤
      (∑ j, |price j-mr|)*ε/(Gr-(P:ℝ)*ε) := by
  dsimp only
  let Gr := ∑ j,qr j
  let mr := (∑ j,price j*qr j)/Gr
  have hG : Gr-(P:ℝ)*ε ≤ ∑ j,q j := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ (abs_le.mp (error j)).1)
    simpa [Gr,Finset.sum_sub_distrib] using hs
  have hpos : 0 < Gr-(P:ℝ)*ε := sub_pos.mpr positive
  have hGpos := hpos.trans_le hG
  have hε : 0 ≤ ε := by
    by_cases hP : P=0
    · subst P
      simp at positive
    · obtain ⟨j⟩ : Nonempty (Fin P) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hP)
      exact (abs_nonneg _).trans (error j)
  have hGr : 0 < Gr := by
    have hh : 0 ≤ (P:ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) hε
    exact hh.trans_lt positive
  have cancel : (∑ j,(price j-mr)*qr j)=0 := by
    simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    change (∑ j,price j*qr j)-((∑ j,price j*qr j)/Gr)*Gr=0
    rw [div_mul_cancel₀ _ hGr.ne',sub_self]
  have identity : (∑ j,(price j-mr)*(q j-qr j))=(∑ j,price j*q j)-mr*(∑ j,q j) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    rw [cancel,sub_zero]
    simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  have num : |(∑ j,price j*q j)-mr*(∑ j,q j)| ≤ (∑ j,|price j-mr|)*ε := by
    rw [← identity]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (error j) (abs_nonneg _)
  refine ⟨hGpos,?_⟩
  change |(∑ j,price j*q j)/(∑ j,q j)-mr| ≤ _
  have id : (∑ j,price j*q j)/(∑ j,q j)-mr=
      ((∑ j,price j*q j)-mr*(∑ j,q j))/(∑ j,q j) := by field_simp
  rw [id,abs_div,abs_of_pos hGpos]
  exact (div_le_div_of_nonneg_right num hGpos.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) hε) hpos hG)

end
end MindFormal.Transactions
