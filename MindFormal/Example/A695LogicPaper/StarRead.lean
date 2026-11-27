import MindFormal.Example.A695LogicPaper.NaturalBank
import MindFormal.Example.A695LogicPaper.DisplayRead

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators

namespace Bank
variable {allow : ℝ} (A : Bank Star.generator Star.occupancy 1 allow)

theorem star_acquired (i j : Fin 4) :
    |A.C.G i j-A.scale*Star.resolvent i j| < precision := by
  have hh := A.acquired i j
  rw [A.rate_eq] at hh
  change |A.C.G i j-bindingRow Star.generator Star.occupancy A.scale 1 i j| < precision at hh
  have hid : bindingRow Star.generator Star.occupancy A.scale 1 i j=
      A.scale*Star.resolvent i j := by
    rw [← Star.learned_entry i j]
    unfold bindingRow
    ring
  rwa [hid] at hh

theorem star_row_error (i : Fin 4) :
    ∑ j,|A.C.G i j-A.scale*Star.leading i j| ≤ 4*precision+3/100000000 := by
  have h₁ : (∑ j,|A.C.G i j-A.scale*Star.resolvent i j|) ≤ 4*precision := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (A.star_acquired i j).le
  have h₂ : (∑ j,|A.scale*Star.resolvent i j-A.scale*Star.leading i j|) ≤
      3/100000000 := by
    simp only [← mul_sub,abs_mul,abs_of_pos A.scale_pos,← Finset.mul_sum]
    have hh := mul_le_mul_of_nonneg_left (Star.omitted_row i) A.scale_pos.le
    have ha : A.scale ≤ 1 := A.amplitude_high
    nlinarith
  have hh := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    abs_sub_le (A.C.G i j) (A.scale*Star.resolvent i j) (A.scale*Star.leading i j)
  rw [Finset.sum_add_distrib] at hh
  linarith

theorem star_frozen_error (dose : Fin 4 → ℝ) (hd : ∀ i,0 ≤ dose i)
    (z : Fin 4 → ℝ)
    (hz : VectorQuery.field A.C.P.activity.σ A.C.P.activity.g A.C.G
      (CueRead.display A.C.P.activity.σ dose) z=z)
    (hzb : ∀ i,0 ≤ z i ∧ z i ≤ 1-A.C.P.activity.g)
    (i : Fin 4) (hi : dose i=0) :
    |z i-max ((∑ j,A.scale*Star.leading i j*CueRead.direct dose j)/
      (sigma*(1+∑ j,dose j))-cutoff) 0| ≤ 4/10^24 := by
  have hh := CueRead.absent_error (M₀ := 1) A.C.P.activity.σ_pos A.C.P.activity.g_pos.le
    (by norm_num : (0:ℝ) ≤ 2) dose hd A.C.G
    (fun i j ↦ A.scale*Star.leading i j) (fun i j ↦ (A.positive i j).le)
    (fun i j ↦ mul_nonneg A.scale_pos.le (Star.leading_nonneg i j))
    A.row_bound (fun i ↦ ?_) A.star_row_error z hz
    (fun i ↦ ⟨(hzb i).1,by linarith [(hzb i).2,A.C.P.activity.g_pos]⟩) i hi
  · rw [A.sigma_eq,A.cutoff_eq] at hh
    refine hh.trans ?_
    norm_num [VectorQuery.rate,sigma,cutoff,precision]
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (Star.leading_row i) A.scale_pos.le).trans
      (by simpa only [mul_one,scale] using A.amplitude_high)

def starScore (dose : Fin 4 → ℝ) : ℝ := dose 0/(1+∑ j,dose j)^2

theorem star_leading (dose : Fin 4 → ℝ) (hd : ∀ i,0 ≤ dose i)
    (i : Fin 4) (hi : dose i=0) :
    (∑ j,A.scale*Star.leading i j*CueRead.direct dose j)/(sigma*(1+∑ j,dose j))=
      if 2 ≤ i.val then A.scale*Star.signal/sigma*starScore dose else 0 := by
  have hden : 1+∑ j,dose j ≠ 0 := ne_of_gt (by
    have hh := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hd j
    linarith)
  have hzero : CueRead.direct dose i=0 := by simp [CueRead.direct,hi]
  have hnum : (∑ j,A.scale*Star.leading i j*CueRead.direct dose j)=
      if 2 ≤ i.val then A.scale*Star.signal*CueRead.direct dose 0 else 0 := by
    fin_cases i
    · suffices A.scale=0 ∨ CueRead.direct dose 0=0 by
        simpa [Star.leading,Fin.sum_univ_succ,Star.signal] using this
      exact Or.inr hzero
    · suffices A.scale=0 ∨ CueRead.direct dose 1=0 by
        simpa [Star.leading,Fin.sum_univ_succ,Star.signal] using this
      exact Or.inr hzero
    · suffices A.scale=0 ∨ CueRead.direct dose 2=0 by
        simpa [Star.leading,Fin.sum_univ_succ,Star.signal] using this
      exact Or.inr hzero
    · suffices A.scale=0 ∨ CueRead.direct dose 3=0 by
        simpa [Star.leading,Fin.sum_univ_succ,Star.signal] using this
      exact Or.inr hzero
  rw [hnum]
  by_cases hi2 : 2 ≤ i.val
  · simp only [ite_eq_left hi2]
    unfold CueRead.direct starScore
    field_simp
  · simp only [ite_eq_right hi2,zero_div]

theorem star_presented (dose : Fin 4 → ℝ) (hd : ∀ i,0 ≤ dose i)
    (hs : ∑ j,dose j ≤ 3) (z : Fin 4 → ℝ)
    (hz : VectorQuery.field A.C.P.activity.σ A.C.P.activity.g A.C.G
      (CueRead.display A.C.P.activity.σ dose) z=z)
    (hzb : ∀ i,0 ≤ z i ∧ z i ≤ 1-A.C.P.activity.g)
    (i : Fin 4) (hi : 1/4 ≤ dose i) : 1/32 ≤ z i := by
  have he := CueRead.direct_error A.C.P.activity.σ_pos A.C.P.activity.g_pos.le
    (by norm_num : (0:ℝ) ≤ 2) dose hd A.C.G A.row_bound z hz
    (fun i ↦ ⟨(hzb i).1,by linarith [(hzb i).2,A.C.P.activity.g_pos]⟩) i
  have hdirect : (1/16:ℝ) ≤ CueRead.direct dose i := by
    unfold CueRead.direct
    apply (le_div_iff₀ (by
      have hh := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hd j
      linarith)).mpr
    linarith
  rw [A.sigma_eq,A.cutoff_eq] at he
  norm_num [VectorQuery.rate,sigma,cutoff] at he
  linarith [(abs_le.mp he).1]

end Bank
end
end MindFormal.A695LogicPaper.Natural
