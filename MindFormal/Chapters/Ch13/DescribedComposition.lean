import MindFormal.Chapters.Ch13.DescribedRace
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.DescribedChoice
noncomputable section
open Set
open scoped BigOperators

/-- PI5b.7, with its unsymmetrized continuation. Every finite paired
composition family is allowed; unequal weights retain an explicit bias
with opposite signs in the two queries. Equal weights are a specialization. -/
theorem composition_separation {K : Type*} [Fintype K]
    (gain loss positive negative : K → ℝ) (F1 F2 : ℝ)
    (hpositive : ∀ k, 0 ≤ positive k) (hnegative : ∀ k, 0 ≤ negative k)
    (hdominance : ∀ k, gain k ≤ loss k)
    (hstrict : ∃ k, 0 < positive k + negative k ∧ gain k < loss k)
    (hF1 : 0 ≤ F1) (hF2 : 0 ≤ F2) :
    let shortfall : ℝ := ∑ k : K, (positive k + negative k) / 2 * (loss k - gain k)
    let bias : ℝ := ∑ k : K, (positive k - negative k) / 2 * (gain k + loss k)
    let delta1 : ℝ := -F1 + (∑ k : K, (positive k * gain k - negative k * loss k))
    let delta2 : ℝ := -F2 + (∑ k : K, (negative k * gain k - positive k * loss k))
    0 < shortfall ∧ delta1 = -F1 - shortfall + bias ∧ delta2 = -F2 - shortfall - bias ∧
      (delta1 < 0 ∧ delta2 < 0 ↔ -F2 - shortfall < bias ∧ bias < F1 + shortfall) ∧
      (|(-F1)| > |(-shortfall)| ↔ F1 > shortfall) ∧
      (|(-F2)| > |(-shortfall)| ↔ F2 > shortfall) ∧
      ((∀ k, positive k = negative k) → bias = 0 ∧
        shortfall = (∑ k : K, positive k * (loss k - gain k)) ∧
        delta1 = -F1 - shortfall ∧ delta2 = -F2 - shortfall) := by
  intro shortfall bias delta1 delta2
  have hterm (k : K) : 0 ≤ (positive k + negative k) / 2 * (loss k - gain k) :=
    mul_nonneg (div_nonneg (add_nonneg (hpositive k) (hnegative k)) (by norm_num))
      (sub_nonneg.mpr (hdominance k))
  obtain ⟨k, hk, hkl⟩ := hstrict
  have hpos : 0 < shortfall := by
    have hp : 0 < (positive k + negative k) / 2 * (loss k - gain k) :=
      mul_pos (by positivity) (sub_pos.mpr hkl)
    exact hp.trans_le (Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ k))
  have e1 : delta1 = -F1 - shortfall + bias := by
    dsimp [delta1, shortfall, bias]
    rw [show -F1 - (∑ k : K, (positive k + negative k) / 2 * (loss k - gain k)) +
      (∑ k : K, (positive k - negative k) / 2 * (gain k + loss k)) =
      -F1 + ((∑ k : K, (positive k - negative k) / 2 * (gain k + loss k)) -
        (∑ k : K, (positive k + negative k) / 2 * (loss k - gain k))) by ring,
      ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have e2 : delta2 = -F2 - shortfall - bias := by
    dsimp [delta2, shortfall, bias]
    rw [show -F2 - (∑ k : K, (positive k + negative k) / 2 * (loss k - gain k)) -
      (∑ k : K, (positive k - negative k) / 2 * (gain k + loss k)) =
      -F2 + (∑ k : K, -((positive k + negative k) / 2 * (loss k - gain k))) -
        (∑ k : K, (positive k - negative k) / 2 * (gain k + loss k)) by simp only [Finset.sum_neg_distrib]; ring,
      show -F2 + (∑ k : K, -((positive k + negative k) / 2 * (loss k - gain k))) -
        (∑ k : K, (positive k - negative k) / 2 * (gain k + loss k)) =
        -F2 + ((∑ k : K, -((positive k + negative k) / 2 * (loss k - gain k))) -
          (∑ k : K, (positive k - negative k) / 2 * (gain k + loss k))) by ring,
      ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨hpos, e1, e2, ?_, ?_, ?_, ?_⟩
  · rw [e1, e2]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [abs_neg, abs_neg, abs_of_nonneg hF1, abs_of_pos hpos]
  · rw [abs_neg, abs_neg, abs_of_nonneg hF2, abs_of_pos hpos]
  · intro heq
    have hb : bias = 0 := by simp [bias, heq]
    refine ⟨hb, ?_, by rw [e1, hb]; ring, by rw [e2, hb]; ring⟩
    apply Finset.sum_congr rfl
    intro j _
    rw [← heq j]
    ring

end
end MindFormal.DescribedChoice
