import MindFormal.Tools.A630GameLearning.Coefficients

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unnecessarySeqFocus false

namespace MindFormal.A630GameLearning
noncomputable section
open Set MeasureTheory A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem comparison_bank_bound {z t : ℝ} (hz : z ∈ Icc (-(1/10):ℝ) (1/10))
    (ht : t ∈ Icc (0:ℝ) 1) (i : Fin 4) (b : Fin 2) :
    Comparison.bank z t i b ∈ Icc (0:ℝ) 1 := by
  have hp := presence_bounds hz i
  have hp0 := presence_bounds hz 0
  have hS0 := Comparison.squareSum_pos z
  have hS : Comparison.squareSum z ∈ Icc (1/10:ℝ) (3/25) := by
    dsimp [Comparison.squareSum]
    have hz2 : z^2 ≤ (1/100:ℝ) := by nlinarith [hz.1,hz.2]
    constructor <;> nlinarith [sq_nonneg z]
  have hη : Comparison.rate b ∈ Icc (1:ℝ) 2 := by unfold Comparison.rate; split_ifs <;> norm_num
  have hc : Comparison.delivered b-Comparison.enteringProjection z b ∈ Icc (0:ℝ) 1 := by
    fin_cases b <;> norm_num [Comparison.delivered,Comparison.enteringProjection]
      <;> constructor <;> linarith [hp0.1,hp0.2]
  have hdiv : (Comparison.delivered b-Comparison.enteringProjection z b)/Comparison.squareSum z ∈ Icc (0:ℝ) 10 := by
    exact ⟨div_nonneg hc.1 hS0.le,(div_le_iff₀ hS0).mpr (by linarith [hc.2,hS.1])⟩
  have hcoef : Comparison.presence z i*((Comparison.delivered b-Comparison.enteringProjection z b)/Comparison.squareSum z) ∈ Icc (0:ℝ) 3 := by
    constructor
    · exact mul_nonneg (le_trans (by norm_num) hp.1) hdiv.1
    · nlinarith [mul_le_mul hp.2 hdiv.2 hdiv.1 (by norm_num : (0:ℝ)≤3/10)]
  have harg : Comparison.rate b*Comparison.squareSum z*t ∈ Icc (0:ℝ) (6/25) := by
    constructor
    · exact mul_nonneg (mul_nonneg (le_trans (by norm_num) hη.1) hS0.le) ht.1
    · have h1 := mul_le_mul hη.2 hS.2 hS0.le (by norm_num : (0:ℝ)≤2)
      nlinarith [mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (le_trans (by norm_num) hη.1) hS0.le)]
  have hexp : 1-Real.exp (-Comparison.rate b*Comparison.squareSum z*t) ∈ Icc (0:ℝ) (6/25) := by
    have he1 := Real.exp_le_one_iff.mpr (show -Comparison.rate b*Comparison.squareSum z*t ≤ 0 by nlinarith [harg.1])
    have he2 := Real.add_one_le_exp (-Comparison.rate b*Comparison.squareSum z*t)
    constructor <;> nlinarith [harg.2]
  have henter : Comparison.entering i b ∈ Icc (0:ℝ) (1/20) := by
    unfold Comparison.entering
    split_ifs <;> norm_num
  unfold Comparison.bank
  constructor
  · exact add_nonneg henter.1 (mul_nonneg hcoef.1 hexp.1)
  · have hh := mul_le_mul hcoef.2 hexp.2 hexp.1 (by norm_num : (0:ℝ)≤3)
    have heq : Comparison.presence z i *
        ((Comparison.delivered b-Comparison.enteringProjection z b)/Comparison.squareSum z) *
        (1-Real.exp (-Comparison.rate b*Comparison.squareSum z*t)) ≤ 18/25 := by
      nlinarith only [hh]
    linarith only [heq,henter.2]

def valueWrite (η κ : ℝ) (x r v : Fin 4→ℝ) (i : Fin 4) : ℝ :=
  η*r i*(κ+∑ j,(x j-2*r j)*v j)

theorem value_write_error {z epsilon η κ E : ℝ}
    (hz : z ∈ Icc (-(1/10):ℝ) (1/10)) (he : epsilon ∈ Icc (0:ℝ) (1/10000000))
    (hη : η ∈ Icc (0:ℝ) 2) (hκ : |κ| ≤ 1) (hE : 0 ≤ E)
    (x r v vb : Fin 4→ℝ)
    (hx : ∀ j, |x j-Comparison.presence z j| ≤ 160*epsilon)
    (hr : ∀ j, |r j-Comparison.presence z j| ≤ 160*epsilon)
    (hv : ∀ j, |v j-vb j| ≤ E) (hb : ∀ j, |vb j| ≤ 1) (i : Fin 4) :
    |valueWrite η κ x r v i-valueWrite η κ (Comparison.presence z) (Comparison.presence z) vb i| ≤ E+1800*epsilon := by
  let p := Comparison.presence z
  have he0 : 0 ≤ epsilon := he.1
  let a : Fin 4→ℝ := fun j ↦ x j-2*r j
  have hp (j : Fin 4) : |p j| = p j := abs_of_nonneg (le_trans (by norm_num) (presence_bounds hz j).1)
  have ha (j : Fin 4) : |a j+p j| ≤ 480*epsilon := by
    have heq : a j+p j = (x j-p j)-2*(r j-p j) := by dsimp [a]; ring
    rw [heq]
    have hh := abs_sub (x j-p j) (2*(r j-p j))
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hh
    linarith [hx j,hr j]
  have hasum : ∑ j,|a j| ≤ 3/5+1920*epsilon := by
    have hh : ∑ j,|a j| ≤ ∑ j,(p j+480*epsilon) := Finset.sum_le_sum fun j _ ↦ by
      have hh' := abs_sub (a j+p j) (p j)
      rw [show a j+p j-p j=a j by ring,hp] at hh'
      linarith [ha j]
    simp only [Finset.sum_add_distrib,p,presence_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hh
    nlinarith only [hh]
  have hri : |r i| ≤ 3/10+160*epsilon := by
    have hh := abs_add_le (r i-p i) (p i)
    rw [sub_add_cancel,hp] at hh
    linarith [hr i,(presence_bounds hz i).2]
  have hforecast : |κ-∑ j,p j*vb j| ≤ 8/5 := by
    have hh := sum_mul_abs_bound p vb hb
    simp only [hp,p,presence_sum,mul_one] at hh
    linarith [abs_sub κ (∑ j,p j*vb j)]
  have hchange : |∑ j,a j*(v j-vb j)| ≤ (3/5+1920*epsilon)*E :=
    (sum_mul_abs_bound a _ hv).trans (mul_le_mul_of_nonneg_right hasum hE)
  have herror : |∑ j,(a j+p j)*vb j| ≤ 1920*epsilon := by
    have hh := (sum_mul_abs_bound (fun j ↦ a j+p j) vb hb).trans
      (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ha j) (by norm_num : (0:ℝ)≤1))
    norm_num [nsmul_eq_mul] at hh
    nlinarith only [hh]
  have hcoeff : 2*(3/10+160*epsilon)*(3/5+1920*epsilon) ≤ 1 := by
    have he2 := mul_le_mul_of_nonneg_left he.2 he.1
    nlinarith [he.1,he.2]
  have he3 := mul_le_mul_of_nonneg_left he.2 he.1
  have htotal : 2*(3/10+160*epsilon)*(1920*epsilon) ≤ 1288*epsilon := by
    nlinarith [he.1]
  have heq : valueWrite η κ x r v i-valueWrite η κ p p vb i =
      η*r i*(∑ j,a j*(v j-vb j))+
      η*(r i-p i)*(κ-∑ j,p j*vb j)+η*r i*(∑ j,(a j+p j)*vb j) := by
    simp only [valueWrite,a,mul_sub,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    have hh : (∑ j,(p j-2*p j)*vb j) = -(∑ j,p j*vb j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp only [sub_mul,Finset.sum_sub_distrib] at hh
    rw [hh]
    ring
  rw [heq]
  have h1 : |η*r i*(∑ j,a j*(v j-vb j))| ≤ E := by
    rw [abs_mul,abs_mul,abs_of_nonneg hη.1]
    calc
      _ ≤ 2*(3/10+160*epsilon)*((3/5+1920*epsilon)*E) :=
        mul_le_mul (mul_le_mul hη.2 hri (abs_nonneg _) (by norm_num)) hchange
          (abs_nonneg _) (by positivity)
      _ = (2*(3/10+160*epsilon)*(3/5+1920*epsilon))*E := by ring
      _ ≤ E := by nlinarith [mul_le_mul_of_nonneg_right hcoeff hE]
  have h2 : |η*(r i-p i)*(κ-∑ j,p j*vb j)| ≤ 512*epsilon := by
    rw [abs_mul,abs_mul,abs_of_nonneg hη.1]
    calc
      _ ≤ 2*(160*epsilon)*(8/5) :=
        mul_le_mul (mul_le_mul hη.2 (hr i) (abs_nonneg _) (by norm_num)) hforecast
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h3 : |η*r i*(∑ j,(a j+p j)*vb j)| ≤ 1288*epsilon := by
    rw [abs_mul,abs_mul,abs_of_nonneg hη.1]
    calc
      _ ≤ 2*(3/10+160*epsilon)*(1920*epsilon) :=
        mul_le_mul (mul_le_mul hη.2 hri (abs_nonneg _) (by norm_num)) herror
          (abs_nonneg _) (by positivity)
      _ ≤ _ := htotal
  have hsum := abs_add_le
    (η*r i*(∑ j,a j*(v j-vb j))+η*(r i-p i)*(κ-∑ j,p j*vb j))
    (η*r i*(∑ j,(a j+p j)*vb j))
  linarith [abs_add_le (η*r i*(∑ j,a j*(v j-vb j)))
    (η*(r i-p i)*(κ-∑ j,p j*vb j))]

end
end MindFormal.A630GameLearning
