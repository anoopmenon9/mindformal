import MindFormal.Chapters.Ch20.OmissionTests.L84.PrimitiveFields
import MindFormal.Chapters.Ch20.OmissionTests.L84.ConcreteMaskedReference
import MindFormal.Chapters.Ch20.OmissionTests.Weakening

set_option linter.style.header false

/-! D1 enclosures on the full examination box. Every incoming column
other than the question is counted in the forcing. The positive binding
loss and the original prediction loss are both retained. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

theorem examination_box_fields {s : MindState (Fin 6) 1 Unit Unit} {t : ℝ}
    (hs : ‖s - maskedExamState t‖ ≤ 1 / 1000) :
    (849/1000 ≤ mindActivity s 2 ∧ mindActivity s 2 ≤ 851/1000) ∧
    (849/1000 ≤ mindTrace s 2 () ∧ mindTrace s 2 () ≤ 851/1000) ∧
    (∀ i : Fin 6, i ≠ 2 → |mindActivity s i| ≤ 1/1000) ∧
    (∀ j : Fin 6, j ≠ 2 → |mindRelation s 0 j| ≤ 1/1000) := by
  have hx (i : Fin 6) := (norm_le_pi_norm (s-maskedExamState t) (.inr (.inl i))).trans hs
  have hr := (norm_le_pi_norm (s-maskedExamState t) (.inr (.inr (.inr (2,()))))).trans hs
  have hW (j : Fin 6) := (norm_le_pi_norm (s-maskedExamState t) (.inl (0,j))).trans hs
  have hx2 : |mindActivity s 2-17/20| ≤ 1/1000 := by
    simpa [mindActivity,maskedExamState,maskedState,exposureLevel] using hx 2
  have hr2 : |mindTrace s 2 ()-17/20| ≤ 1/1000 := by
    simpa [mindTrace,maskedExamState,maskedState,exposureLevel] using hr
  refine ⟨⟨by linarith [(abs_le.mp hx2).1],by linarith [(abs_le.mp hx2).2]⟩,
    ⟨by linarith [(abs_le.mp hr2).1],by linarith [(abs_le.mp hr2).2]⟩,?_,?_⟩
  · intro i hi
    simpa [mindActivity,maskedExamState,maskedState,hi] using hx i
  · intro j hj
    simpa [mindRelation,maskedExamState,maskedState,hj] using hW j

theorem examination_other_row {s : MindState (Fin 6) 1 Unit Unit} {t : ℝ}
    (hs : ‖s - maskedExamState t‖ ≤ 1 / 1000) :
    |∑ j ∈ Finset.univ.erase (2 : Fin 6), mindRelation s 0 j * mindActivity s j| ≤
      1/200000 := by
  have hf := examination_box_fields hs
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase (2 : Fin 6), |mindRelation s 0 j * mindActivity s j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase (2 : Fin 6), (1/1000000 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj2 : j ≠ 2 := (Finset.mem_erase.mp hj).1
      rw [abs_mul]
      exact (mul_le_mul (hf.2.2.2 j hj2) (hf.2.2.1 j hj2)
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    _ = _ := by norm_num

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

/-- The entire reference box, not just its central row, satisfies the
source's weakening hypotheses. The zero response drive follows from the
permitted input and native held-question pulse. -/
theorem examination_D1 (u q : Fin 6 → ℝ) (s : MindState (Fin 6) 1 Unit Unit) {t : ℝ}
    (hu : u 0 = 0) (hq : q = heldMode (some 2)) (hp : PhysicalMindState s)
    (hs : ‖s - maskedExamState t‖ ≤ 1 / 1000) :
    let D := (exposureInstance hν hlam noise).drift
    let m := D.gain (fun k b ↦ |assembledResidual D u s k b|)
    let p := D.presence (mindTrace s 2)
    D.drive (u 0) (q 0) (mindValue s 0) = 0 ∧
    7/10 ≤ writerLoss D.β m p (mindActivity s 2) (mindActivity s 0) ∧
    writerForcing D.β m p 0
      (∑ j ∈ Finset.univ.erase (2 : Fin 6), mindRelation s 0 j * mindActivity s j)
      (mindActivity s 0) ≤ 90 := by
  intro D m p
  have hf := examination_box_fields hs
  have ho := (abs_le.mp (examination_other_row hs)).1
  have hx0 := (abs_le.mp (hf.2.2.1 0 (by decide))).2
  have hx0n := hp.1 0
  have hm : m = 100000 := omission_gain hν hlam noise _
  have hpr : p = mindTrace s 2 () := omission_presence hν hlam noise _
  have hβ : D.β = exposureBeta := omission_beta hν hlam noise
  have he : D.drive (u 0) (q 0) (mindValue s 0) = 0 := by
    rw [omission_drive hν hlam noise,hu,hq]
    norm_num [heldMode]
  refine ⟨he,?_,?_⟩
  · rw [writerLoss,hm,hpr,hβ]
    norm_num [exposureBeta]
    nlinarith [mul_self_nonneg (mindTrace s 2 ()-mindActivity s 2),
      mul_nonneg (sub_nonneg.mpr hf.2.1.1) (sub_nonneg.mpr hf.1.1)]
  · have hb : exposureBeta ∈ Icc (0 : ℝ) 1 := by norm_num [exposureBeta]
    have hh := omission_forcing_upper hb (by norm_num : (0 : ℝ) ≤ 100000)
      (show 0 ≤ p by rw [hpr]; exact hp.2 2 ())
      (le_refl (100000 : ℝ)) (show p ≤ 851/1000 by rw [hpr]; exact hf.2.1.2)
      (rfl : (0 : ℝ) = 0) ho hx0 (by norm_num : (0 : ℝ) ≤ 1/1000)
      (by norm_num : (0 : ℝ) ≤ 1/200000)
    rw [hm,hβ]
    norm_num [exposureBeta] at hh ⊢
    linarith

end
end MindFormal.OmissionTests.L84
