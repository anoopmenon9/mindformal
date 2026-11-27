import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Curves
set_option linter.style.header false

namespace MindFormal.DescriptionWeights
noncomputable section
open DescriptionWeightsAlgebra
open scoped BigOperators
variable {C : Type*} [Fintype C] {σ : ℝ}

theorem full_comparison (U S : Field C σ) (i : C) {χ g : ℝ}
    (hσ : 0 < σ) (hχ : 0 < χ) (hg : 0 ≤ g) :
    (0 ≤ U.z i / U.total - g → 0 ≤ S.z i / S.total - g →
      S.weight χ g i - U.weight χ g i =
        (U.total * (S.z i - U.z i) - U.z i * (S.total - U.total)) /
          (χ * U.total * S.total) ∧
      (S.weight χ g i < U.weight χ g i ↔
        U.total * (S.z i - U.z i) < U.z i * (S.total - U.total))) ∧
    (∀ K : ℝ, 0 < K → U.total = S.total + K → S.z i = U.z i →
      U.weight χ g i ≤ S.weight χ g i ∧
      (U.weight χ g i < S.weight χ g i ↔ g < S.z i / S.total) ∧
      (S.z i / S.total ≤ g → U.weight χ g i = 0 ∧ S.weight χ g i = 0) ∧
      (0 < S.z i → 0 ≤ S.z i / S.total - g → 0 ≤ U.z i / U.total - g →
        S.weight χ g i - U.weight χ g i =
          S.z i * K / (χ * S.total * (S.total + K)) ∧
        0 < S.weight χ g i - U.weight χ g i)) := by
  have hU := U.total_pos hσ
  have hS := S.total_pos hσ
  constructor
  · intro ha hb
    have hP : 0 < U.total + (S.total - U.total) := by simpa using hS
    have hd := field_difference (χ := χ) (dz := S.z i - U.z i) hχ.ne'
      hU.ne' hP.ne' ha (by simpa using hb)
    have hr := reversal (χ := χ) (dz := S.z i - U.z i)
      hχ hU hP ha (by simpa using hb)
    simpa [Field.weight_eq] using And.intro hd hr
  · intro K hK hpool hown
    have hm := removed_load hχ hg (S.nonneg i) hS hK
    have he : U.weight χ g i = read χ g (S.z i) (S.total + K) := by
      rw [Field.weight_eq, hpool, ← hown]
    rw [he, Field.weight_eq]
    refine ⟨hm.1, hm.2.1, ?_, ?_⟩
    · intro ha
      have hu : S.z i / (S.total + K) ≤ g :=
        (div_le_div_of_nonneg_left (S.nonneg i) hS (by linarith)).trans ha
      exact hm.2.2 hu ha
    · intro hz ha hb
      rw [← hown, hpool] at hb
      exact matched_gain hχ hS hK hz ha hb

theorem common_pool (F G : Field C σ) (i j : C) {χ g : ℝ}
    (hσ : 0 < σ) (hχ : 0 < χ)
    (hi : G.z i = F.z i) (hj : G.z j = F.z j)
    (hactive : 0 ≤ F.z i / F.total - g ∧ 0 ≤ F.z j / F.total - g ∧
      0 ≤ G.z i / G.total - g ∧ 0 ≤ G.z j / G.total - g) :
    F.weight χ g i - F.weight χ g j = (F.z i - F.z j) / (χ * F.total) ∧
    G.weight χ g i - G.weight χ g j =
      (F.total / G.total) * (F.weight χ g i - F.weight χ g j) ∧
    ((0 < G.weight χ g i - G.weight χ g j) ↔ 0 < F.weight χ g i - F.weight χ g j) ∧
    ((G.weight χ g i = G.weight χ g j) ↔ F.weight χ g i = F.weight χ g j) ∧
    ((G.weight χ g i - G.weight χ g j < 0) ↔ F.weight χ g i - F.weight χ g j < 0) ∧
    (F.z i = F.z j → G.weight χ g i = G.weight χ g j) := by
  have hF := F.total_pos hσ
  have hG := G.total_pos hσ
  have hf : F.weight χ g i - F.weight χ g j = (F.z i - F.z j) / (χ * F.total) := by
    rw [Field.weight_eq, Field.weight_eq, read_active hactive.1, read_active hactive.2.1]
    field_simp
    ring
  have he : G.weight χ g i - G.weight χ g j =
      (F.total / G.total) * (F.weight χ g i - F.weight χ g j) := by
    rw [hf, Field.weight_eq, Field.weight_eq, read_active hactive.2.2.1,
      read_active hactive.2.2.2, hi, hj]
    field_simp
    ring
  have hr : 0 < F.total / G.total := div_pos hF hG
  refine ⟨hf, he, ?_, ?_, ?_, ?_⟩
  · rw [he, mul_pos_iff_of_pos_left hr]
  · rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right hr.ne', sub_eq_zero]
  · rw [he]
    constructor
    · intro h
      by_contra hn
      have hn' := le_of_not_gt hn
      nlinarith [mul_nonneg hr.le hn']
    · intro hb
      exact mul_neg_of_pos_of_neg hr hb
  · intro heq
    rw [← sub_eq_zero, he, hf, heq, sub_self, zero_div, mul_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem calibration_on_run (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (t χ : ℝ) (i : Fin N) (hχ : 0 < χ) :
    let G := E.supportHistory ω
    let F := runField E ω t
    F.weight χ G.data.activity.g i = read χ G.data.activity.g (F.z i) F.total ∧
    (∀ p : ℝ, 0 < p → (F.weight χ G.data.activity.g i = p ↔
      F.z i = F.total * (G.data.activity.g + χ * p))) ∧
    (F.weight χ G.data.activity.g i = 0 ↔ F.z i ≤ G.data.activity.g * F.total) ∧
    (∀ (A : Type) [Fintype A] (label : A ↪ Fin N) (p : A → ℝ) (L : ℝ),
      0 < L → (∀ a, 0 < p a) → (∑ a, p a) = 1 →
      F.total = L + ∑ a, F.z (label a) →
      (∀ a, F.weight χ G.data.activity.g (label a) = p a) →
      (Fintype.card A : ℝ) * G.data.activity.g + χ < 1 ∧
      F.total = L / (1 - (Fintype.card A : ℝ) * G.data.activity.g - χ)) ∧
    (∀ error : ℝ, |G.x t i - G.target i t| ≤ error →
      |G.x t i / χ - F.weight χ G.data.activity.g i| ≤ error / χ) := by
  intro G F
  have hP := F.total_pos G.data.activity.σ_pos
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact read_calibration hχ hP hp
  · exact read_zero hχ hP
  · intro A _ label p L hL hp hsum htotal hcal
    have hz : ∀ a, F.z (label a) = F.total * (G.data.activity.g + χ * p a) := by
      intro a
      exact (read_calibration hχ hP (hp a)).mp (hcal a)
    have h := SupportRead.positive_calibration_pool hL hP p (fun a ↦ F.z (label a))
      hsum hz htotal
    exact ⟨by linarith [h.1], h.2⟩
  · intro error he
    rw [runField_target]
    exact Judgment.read_of_enclosure hχ he

end
end MindFormal.DescriptionWeights
