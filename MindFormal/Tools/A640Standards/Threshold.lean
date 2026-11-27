import Mathlib

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open scoped BigOperators

/-- The endpoints are different because awareness includes equality. The
largest tested nonconclusion is attained in the finite battery. -/
theorem threshold_interval {Q : Type*} (p : Q → ℝ) (entails : Q → Prop)
    (certain : ∀ q, entails q → p q = 1)
    (qYes qNo : Q) (yes : entails qYes) (no : ¬ entails qNo)
    (largest : ∀ q, ¬ entails q → p q ≤ p qNo) (θ : ℝ) :
    (∀ q, (θ ≤ p q ↔ entails q)) ↔ p qNo < θ ∧ θ ≤ 1 := by
  constructor
  · intro h
    exact ⟨lt_of_not_ge (fun hn ↦ no ((h qNo).mp hn)),
      (certain qYes yes) ▸ ((h qYes).mpr yes)⟩
  · rintro ⟨hn,hy⟩ q
    constructor
    · intro hq
      by_contra he
      exact (not_le.mpr hn) (hq.trans (largest q he))
    · intro he
      simpa only [certain q he] using hy

/-- Sharp uniform error interval. Necessity uses the two admissible extreme
errors at an attained worst nonconclusion and a certain conclusion. -/
theorem robust_threshold_interval {Q : Type*} (p : Q → ℝ) (entails : Q → Prop)
    (certain : ∀ q, entails q → p q = 1)
    (qYes qNo : Q) (yes : entails qYes) (no : ¬ entails qNo)
    (largest : ∀ q, ¬ entails q → p q ≤ p qNo) {ε θ : ℝ} (hε : 0 ≤ ε) :
    (∀ q x, |x-p q| ≤ ε → (θ ≤ x ↔ entails q)) ↔
      p qNo + ε < θ ∧ θ ≤ 1-ε := by
  constructor
  · intro h
    constructor
    · have hx : |(p qNo+ε)-p qNo| ≤ ε := by simp [abs_of_nonneg hε]
      exact lt_of_not_ge (fun he ↦ no ((h qNo _ hx).mp he))
    · have hx : |(1-ε)-p qYes| ≤ ε := by rw [certain qYes yes]; simp [abs_of_nonneg hε]
      exact (h qYes _ hx).mpr yes
  · rintro ⟨hn,hy⟩ q x hx
    have he := abs_le.mp hx
    constructor
    · intro hθ
      by_contra hnot
      have hp := largest q hnot
      linarith
    · intro hq
      rw [certain q hq] at he
      linarith [he.1]

theorem robust_interval_nonempty (Δ ε : ℝ) :
    (∃ θ : ℝ, 1-Δ+ε < θ ∧ θ ≤ 1-ε) ↔ 2*ε < Δ := by
  constructor
  · rintro ⟨θ,h1,h2⟩
    linarith
  · intro h
    exact ⟨1-Δ/2, by linarith, by linarith⟩

/-- The finite positive-evidence support lemma. Every positive summand
must vanish, so probability one is precisely semantic implication. -/
theorem positive_evidence_certain_iff {W : Type*} [Fintype W]
    (weight : W → ℝ) (positive : ∀ w, 0 < weight w)
    (evidence conclusion : W → Prop) [DecidablePred evidence] [DecidablePred conclusion]
    (mass : 0 < ∑ w, if evidence w then weight w else 0) :
    ((∑ w, if evidence w ∧ conclusion w then weight w else 0) /
      (∑ w, if evidence w then weight w else 0) = 1) ↔
      ∀ w, evidence w → conclusion w := by
  have diff : (∑ w, if evidence w then weight w else 0) -
      (∑ w, if evidence w ∧ conclusion w then weight w else 0) =
      ∑ w, if evidence w ∧ ¬ conclusion w then weight w else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases he : evidence w <;> by_cases hc : conclusion w <;> simp [he,hc]
  rw [div_eq_one_iff_eq mass.ne']
  constructor
  · intro he w hw
    by_contra hc
    have hz : (∑ w, if evidence w ∧ ¬ conclusion w then weight w else 0)=0 := by
      rw [← diff,he,sub_self]
    have hn : ∀ w, 0 ≤ (if evidence w ∧ ¬ conclusion w then weight w else 0) := by
      intro w
      split_ifs
      · exact (positive w).le
      · exact le_rfl
    have hw0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ hn w)).mp hz w (Finset.mem_univ w)
    simp only [hw,hc,not_false_eq_true,and_self,ite_true] at hw0
    exact (ne_of_gt (positive w)) hw0
  · intro h
    apply Finset.sum_congr rfl
    intro w _
    by_cases he : evidence w
    · simp [he,h w he]
    · simp [he]

end
end MindFormal.A640Standards
