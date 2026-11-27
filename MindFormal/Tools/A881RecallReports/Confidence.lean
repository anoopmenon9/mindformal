import MindFormal.Tools.CompanionAttention.FailureTransfer

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory

def accountMax {I : Type*} (Q : Finset I) (hne : Q.Nonempty) (x : I → ℝ) : ℝ :=
  Q.sup' hne x

/-- All declared competitors enter the maximum, even if its maximizer changes. -/
theorem account_max_error {I : Type*} (Q : Finset I) (hne : Q.Nonempty)
    (x y error : I → ℝ) (hb : ∀ i ∈ Q, |x i - y i| ≤ error i) :
    |accountMax Q hne x - accountMax Q hne y| ≤ accountMax Q hne error := by
  have hi (f : I → ℝ) (i : I) (h : i ∈ Q) : f i ≤ accountMax Q hne f :=
    Finset.le_sup' f h
  have hxy : accountMax Q hne x ≤ accountMax Q hne y + accountMax Q hne error := by
    apply Finset.sup'_le
    intro i h
    linarith [(abs_le.mp (hb i h)).2, hi y i h, hi error i h]
  have hyx : accountMax Q hne y ≤ accountMax Q hne x + accountMax Q hne error := by
    apply Finset.sup'_le
    intro i h
    linarith [(abs_le.mp (hb i h)).1, hi x i h, hi error i h]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem account_max_interval {I : Type*} (Q : Finset I) (hne : Q.Nonempty)
    (x y error : I → ℝ) (h0 : ∀ i ∈ Q, 0 ≤ x i)
    (hb : ∀ i ∈ Q, |x i - y i| ≤ error i) :
    accountMax Q hne (fun i ↦ max (y i - error i) 0) ≤ accountMax Q hne x ∧
      accountMax Q hne x ≤ accountMax Q hne (fun i ↦ y i + error i) := by
  constructor
  · apply Finset.sup'_le
    intro i hi
    apply (max_le_iff.mpr ⟨by linarith [(abs_le.mp (hb i hi)).1], h0 i hi⟩).trans
    exact Finset.le_sup' x hi
  · apply Finset.sup'_le
    intro i hi
    exact (show x i ≤ y i + error i by linarith [(abs_le.mp (hb i hi)).2]).trans
      (Finset.le_sup' (fun i ↦ y i + error i) hi)

theorem confidence_interval {I : Type*} (Q : Finset I) (hne : Q.Nonempty)
    (x y error : I → ℝ) (event : I) (h0 : ∀ i, 0 ≤ x i)
    (hb : ∀ i, |x i - y i| ≤ error i) :
    x event - accountMax Q hne x ∈
      Icc (max (y event - error event) 0 -
        accountMax Q hne (fun i ↦ y i + error i))
      (y event + error event - accountMax Q hne (fun i ↦ max (y i - error i) 0)) := by
  have hQ := account_max_interval Q hne x y error (fun i _ ↦ h0 i) (fun i _ ↦ hb i)
  have hR : max (y event - error event) 0 ≤ x event :=
    max_le (by linarith [(abs_le.mp (hb event)).1]) (h0 event)
  exact ⟨by linarith [hQ.2], by linarith [hQ.1, (abs_le.mp (hb event)).2]⟩

theorem confidence_category_gap (F : ℝ → ℝ) (hF : Monotone F)
    {zH zL loH hiL : ℝ} (hH : loH ≤ zH) (hL : zL ≤ hiL) :
    F loH - F hiL ≤ F zH - F zL := by
  linarith [hF hH, hF hL]

end
end MindFormal.A881RecallReports
