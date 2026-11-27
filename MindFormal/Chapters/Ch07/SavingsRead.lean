import MindFormal.Chapters.Ch07.PracticeSequence
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Counted elapsed time, the exact LI1.6 denominator bill and finite
savings/flattening margins. These operate on the existing native record. -/
namespace MindFormal.SavingsRead
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

theorem ratio_error {d d0 db d0b b b0 : ℝ} (hd0 : 0<d0b) (hb0 : b0<d0b)
    (hdb : 0≤db) (hden : |d0-d0b|≤b0) (hnum : |d-db|≤b) :
    0<d0 ∧ |(1-d/d0)-(1-db/d0b)| ≤ b/(d0b-b0)+db*b0/(d0b*(d0b-b0)) := by
  have hden' := abs_le.mp hden
  have h0 : 0<d0b-b0 := by linarith
  have hd : 0<d0 := by linarith [hden'.1]
  have hb : 0≤b := (abs_nonneg _).trans hnum
  have hb0' : 0≤b0 := (abs_nonneg _).trans hden
  have hid : (1-d/d0)-(1-db/d0b)=-(d-db)/d0+db*(d0-d0b)/(d0*d0b) := by
    field_simp
    ring
  have h1 : |-(d-db)/d0|≤b/(d0b-b0) := by
    rw [abs_div,abs_neg,abs_of_pos hd]
    exact (div_le_div_of_nonneg_right hnum hd.le).trans
      (div_le_div_of_nonneg_left hb h0 (by linarith [hden'.1]))
  have h2 : |db*(d0-d0b)/(d0*d0b)|≤db*b0/(d0b*(d0b-b0)) := by
    rw [abs_div,abs_mul,abs_of_nonneg hdb,abs_of_pos (mul_pos hd hd0)]
    have h := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hden hdb)
      (mul_pos hd hd0).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hdb hb0') (mul_pos hd0 h0)
        (by nlinarith [hden'.1]))
    exact h
  refine ⟨hd,?_⟩
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem fall {a b ar br ea eb : ℝ} (ha : |a-ar|≤ea) (hb : |b-br|≤eb)
    (margin : ea+eb<ar-br) : b<a := by
  have := abs_le.mp ha
  have := abs_le.mp hb
  linarith

theorem flatten {a b c ar br cr ea eb ec w : ℝ} (hw : 0≤w) (hw1 : w≤1)
    (ha : |a-ar|≤ea) (hb : |b-br|≤eb) (hc : |c-cr|≤ec)
    (margin : w*ea+(1-w)*ec+eb<w*ar+(1-w)*cr-br) :
    b<w*a+(1-w)*c := by
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hw
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hc).1 (show 0≤1-w by linarith)
  have h3 := (abs_le.mp hb).2
  linarith

def time {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J] (C : StateLearning Ω N n T Λ J)
    {K : ℕ} (coeff : Fin K → ℝ) (z : Ω) : ℝ := ∑ q, coeff q*(C.run.record q.val z).1

theorem time_error {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J] (C : StateLearning Ω N n T Λ J)
    {K : ℕ} (coeff center radius : Fin K → ℝ) (z : Ω)
    (he : ∀ q, |(C.run.record q.val z).1-center q|≤radius q) :
    |time C coeff z-∑ q, coeff q*center q|≤∑ q, |coeff q| * radius q :=
  finite_contrast_error coeff (fun q ↦ (C.run.record q.val z).1) center radius he

/-- Joint failure is a union bill; no independence of arms, events or
preparations is used. -/
theorem joint {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] (mu : Measure Ω)
    [IsProbabilityMeasure mu] (good : A → Set Ω) (hm : ∀ a, MeasurableSet (good a))
    (eps : A → ℝ) (he : ∀ a, 1-eps a≤ mu.real (good a)) :
    MeasurableSet (⋂ a,good a) ∧ 1-∑ a,eps a≤ mu.real (⋂ a,good a) := by
  have hb a : mu.real ((good a)ᶜ)≤eps a := by
    have h := probReal_add_probReal_compl (μ := mu) (hm a)
    linarith [he a]
  have hj : mu.real (⋃ a,((good a)ᶜ))≤∑ a,eps a :=
    (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦ hb a)
  have hmeas := MeasurableSet.iInter hm
  have hc := probReal_add_probReal_compl (μ := mu) hmeas
  rw [compl_iInter] at hc
  exact ⟨hmeas,by linarith⟩

end
end MindFormal.SavingsRead
