import MindFormal.Example.A695LogicPaper.NaturalWorld
import MindFormal.Tools.A695LogicPaper.CountMargins

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators

def realCountDose (w : Word) (i : Port) : ℝ := countDose w i

namespace Bank
variable {Q : Generator (Fin 4)} {d : Fin 4 → ℝ} {q : ℝ≥0} {allow : ℝ}
    (A : Bank Q d q allow)

def countAlpha : ℝ := 3/32-A.C.P.activity.g

theorem count_alpha_bounds :
    0 < A.countAlpha ∧ A.countAlpha < 1/10 ∧ 6*clearance < A.countAlpha := by
  rw [countAlpha,A.cutoff_eq]
  norm_num [cutoff,sigma,clearance]

/-- The fast teaching choice leaves enough room for the higher count bar. -/
theorem amplitude_large : (99/100:ℝ) < A.scale := by
  have hν := A.C.P.activity.ν_pos
  have hfast := A.fast
  rw [inv_lt_iff_one_lt_mul₀ hν] at hfast
  have hU := A.input_rate
  have hσ := A.sigma_eq
  have hden : 0 < A.C.P.activity.σ+A.C.D.U :=
    add_pos A.C.P.activity.σ_pos A.C.D.U_pos
  have hquot : (999/1000:ℝ) < A.C.D.U/(A.C.P.activity.σ+A.C.D.U) := by
    apply (lt_div_iff₀ hden).mpr
    rw [hU,hσ]
    norm_num [fastGoal,sigma] at hfast ⊢
    nlinarith
  unfold scale amplitude
  rw [A.cutoff_eq]
  norm_num [cutoff,sigma] at *
  linarith

/-- The count-two read is separated using the full recurrence and pool. -/
theorem count_word_margins (w : Word) (z : Port → ℝ)
    (hz : VectorQuery.field A.C.P.activity.σ A.C.P.activity.g A.C.G
      (CueRead.display A.C.P.activity.σ (realCountDose w)) z=z)
    (hzb : ∀ i,0 ≤ z i ∧ z i ≤ 1-A.C.P.activity.g) :
    ∀ i,if countTwo w.list i then A.countAlpha+2/1000 ≤ z i
      else z i+2/1000 ≤ A.countAlpha := by
  have hd (i : Port) : 0 ≤ realCountDose w i := by
    dsimp only [realCountDose]
    exact_mod_cast (count_dose_margins w).1 i
  have hzg (i : Port) : z i ≤ 1 := by linarith [(hzb i).2,A.C.P.activity.g_pos]
  intro i
  have he := CueRead.direct_error A.C.P.activity.σ_pos A.C.P.activity.g_pos.le
    (by norm_num : (0:ℝ) ≤ 2) (realCountDose w) hd A.C.G A.row_bound z hz
    (fun j ↦ ⟨(hzb j).1,hzg j⟩) i
  have hh := (count_dose_margins w).2.2 i
  have hcast : CueRead.direct (realCountDose w) i=
      ((countDose w i/(1+∑ j,countDose w j):ℚ):ℝ) := by
    simp only [CueRead.direct,realCountDose,Rat.cast_div,Rat.cast_add,Rat.cast_one,
      Rat.cast_sum]
  rw [hcast] at he
  rw [A.sigma_eq,A.cutoff_eq] at he
  split_ifs with hb
  · rw [ite_eq_left hb] at hh
    have hl := (Rat.cast_le (K := ℝ)).mpr hh
    norm_num [countAlpha,A.cutoff_eq,cutoff,sigma,VectorQuery.rate] at *
    linarith [(abs_le.mp he).1]
  · rw [ite_eq_right hb] at hh
    have hl := (Rat.cast_le (K := ℝ)).mpr hh
    norm_num [countAlpha,A.cutoff_eq,cutoff,sigma,VectorQuery.rate] at *
    linarith [(abs_le.mp he).2]

end Bank
end
end MindFormal.A695LogicPaper.Natural
