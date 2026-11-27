import MindFormal.Example.A695LogicPaper.NaturalBank
import MindFormal.Example.A695LogicPaper.DisplayRead
import MindFormal.Tools.A695LogicPaper.CycleEpisodes

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators

namespace Bank
variable {allow : ℝ} (A : Bank Cycle.generator Cycle.occupancy 1 allow)

theorem cycle_acquired (i j : Fin 4) :
    |A.C.G i j-A.scale*Cycle.resolvent j i| < precision := by
  have hh := A.acquired i j
  rw [A.rate_eq] at hh
  change |A.C.G i j-bindingRow Cycle.generator Cycle.occupancy A.scale 1 i j| < precision at hh
  have hid : bindingRow Cycle.generator Cycle.occupancy A.scale 1 i j=
      A.scale*Cycle.resolvent j i := by
    rw [← Cycle.learned_entry i j]
    unfold bindingRow
    ring
  rwa [hid] at hh

theorem cycle_row_error (i : Fin 4) :
    ∑ j,|A.C.G i j-A.scale*Cycle.leading i j| ≤ 4*precision+1/1000000 := by
  have h₁ : (∑ j,|A.C.G i j-A.scale*Cycle.resolvent j i|) ≤ 4*precision := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (A.cycle_acquired i j).le
  have h₂ : (∑ j,|A.scale*Cycle.resolvent j i-A.scale*Cycle.leading i j|) ≤
      1/1000000 := by
    simp only [← mul_sub,abs_mul,abs_of_pos A.scale_pos,← Finset.mul_sum]
    have hh := mul_le_mul_of_nonneg_left (Cycle.omitted_row i) A.scale_pos.le
    have ha : A.scale ≤ 1 := A.amplitude_high
    nlinarith
  have hh := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    abs_sub_le (A.C.G i j) (A.scale*Cycle.resolvent j i) (A.scale*Cycle.leading i j)
  rw [Finset.sum_add_distrib] at hh
  linarith

theorem cycle_frozen_error (dose : Fin 4 → ℝ) (hd : ∀ i,0 ≤ dose i)
    (z : Fin 4 → ℝ)
    (hz : VectorQuery.field A.C.P.activity.σ A.C.P.activity.g A.C.G
      (CueRead.display A.C.P.activity.σ dose) z=z)
    (hzb : ∀ i,0 ≤ z i ∧ z i ≤ 1-A.C.P.activity.g)
    (i : Fin 4) (hi : dose i=0) :
    |z i-max ((∑ j,A.scale*Cycle.leading i j*CueRead.direct dose j)/
      (sigma*(1+∑ j,dose j))-cutoff) 0| ≤ 2/10^22 := by
  have hh := CueRead.absent_error (M₀ := 1) A.C.P.activity.σ_pos A.C.P.activity.g_pos.le
    (by norm_num : (0:ℝ) ≤ 2) dose hd A.C.G
    (fun i j ↦ A.scale*Cycle.leading i j) (fun i j ↦ (A.positive i j).le)
    (fun i j ↦ mul_nonneg A.scale_pos.le (Cycle.leading_nonneg i j))
    A.row_bound (fun i ↦ ?_) A.cycle_row_error z hz
    (fun i ↦ ⟨(hzb i).1,by linarith [(hzb i).2,A.C.P.activity.g_pos]⟩) i hi
  · rw [A.sigma_eq,A.cutoff_eq] at hh
    refine hh.trans ?_
    norm_num [VectorQuery.rate,sigma,cutoff,precision]
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (Cycle.leading_row i) A.scale_pos.le).trans
      (by simpa only [mul_one,scale] using A.amplitude_high)

def cycleScore (dose : Fin 4 → ℝ) (i : Fin 4) : ℝ := dose (Cycle.predecessor i)/(1+∑ j,dose j)^2

theorem cycle_leading (dose : Fin 4 → ℝ) (hd : ∀ i,0 ≤ dose i)
    (i : Fin 4) (hi : dose i=0) :
    (∑ j,A.scale*Cycle.leading i j*CueRead.direct dose j)/(sigma*(1+∑ j,dose j))=
      A.scale*Cycle.signal/sigma*cycleScore dose i := by
  have hden : 1+∑ j,dose j ≠ 0 := ne_of_gt (by
    have hh := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hd j
    linarith)
  have hzero : CueRead.direct dose i=0 := by simp [CueRead.direct,hi]
  have hnum : (∑ j,A.scale*Cycle.leading i j*CueRead.direct dose j)=
      A.scale*Cycle.signal*CueRead.direct dose (Cycle.predecessor i) := by
    have hdiag : A.scale*Cycle.diagonal*CueRead.direct dose i=0 := by rw [hzero,mul_zero]
    fin_cases i <;>
      simpa [Cycle.leading,Cycle.predecessor,Fin.sum_univ_succ] using hdiag
  rw [hnum]
  unfold CueRead.direct cycleScore
  field_simp

theorem cycle_presented (dose : Fin 4 → ℝ) (hd : ∀ i,0 ≤ dose i)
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
