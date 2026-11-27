import MindFormal.Example.A695LogicPaper.CycleRead
import MindFormal.Example.A695LogicPaper.NaturalWorld
import MindFormal.Tools.A695LogicPaper.CycleWords

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators

namespace Bank
variable {allow : ℝ} (A : Bank Cycle.generator Cycle.occupancy 1 allow)

def cycleAlpha : ℝ := A.scale*Cycle.signal/(32*sigma)

theorem cycle_alpha_bounds :
    0 < A.cycleAlpha ∧ A.cycleAlpha < 1/1000 ∧ 6*clearance < A.cycleAlpha := by
  have ha : (3/8:ℝ) ≤ A.scale := A.amplitude_low
  have hb : A.scale ≤ 1 := A.amplitude_high
  dsimp [cycleAlpha]
  norm_num [Cycle.signal,sigma,clearance] at *
  constructor
  · positivity
  · constructor <;> nlinarith

theorem cycle_score_cast (w : Word) (i : Port) :
    cycleScore (realDose 0 w) i=(cycleWordScore w i:ℝ) := by
  simp only [cycleScore,realDose,cycleWordScore,Rat.cast_div,Rat.cast_pow,Rat.cast_add,
    Rat.cast_one,Rat.cast_sum]

/-- The exact directed-cycle read has a strict margin for every word.
The omitted reverse links are paid by the acquired row bound. -/
theorem cycle_word_margins (w : Word) (z : Port → ℝ)
    (hz : VectorQuery.field A.C.P.activity.σ A.C.P.activity.g A.C.G
      (CueRead.display A.C.P.activity.σ (realDose 0 w)) z=z)
    (hzb : ∀ i,0 ≤ z i ∧ z i ≤ 1-A.C.P.activity.g) :
    ∀ i,if cycle w.list i then A.cycleAlpha+2*clearance ≤ z i
      else z i+2*clearance ≤ A.cycleAlpha := by
  have hword := word_margins 0 w
  have hd (i : Port) : 0 ≤ realDose 0 w i := by
    dsimp only [realDose]
    exact_mod_cast hword.1 i
  have hsum : ∑ i,realDose 0 w i ≤ 3 := by
    dsimp only [realDose]
    exact_mod_cast hword.2.1
  intro i
  by_cases hm : w.list.contains i
  · have hrel : cycle w.list i := by
      unfold cycle
      rw [hm]
      rfl
    simp only [hrel,↓reduceIte]
    have hdi : (1/4:ℝ) ≤ realDose 0 w i := by
      have hh := hword.2.2.1 i
      rw [ite_eq_left hm] at hh
      dsimp only [realDose]
      have hx : (((1/4:ℚ):ℝ)) ≤ (wordDose 0 w.list i:ℝ) := Rat.cast_le.mpr hh
      norm_num at hx
      exact hx
    have hp := A.cycle_presented (realDose 0 w) hd hsum z hz hzb i hdi
    have ha := A.cycle_alpha_bounds.2.1
    norm_num [clearance] at *
    linarith
  · have hdi : realDose 0 w i=0 := by
      have hh := hword.2.2.1 i
      rw [ite_eq_right hm] at hh
      dsimp only [realDose]
      exact_mod_cast hh
    have he := A.cycle_frozen_error (realDose 0 w) hd z hz hzb i hdi
    rw [A.cycle_leading (realDose 0 w) hd i hdi,cycle_score_cast] at he
    have hs := cycle_word_scores w i hm
    split_ifs with hr
    · rw [ite_eq_left hr] at hs
      have hscore : (1/16:ℝ) ≤ (cycleWordScore w i:ℝ) := by
        have hx := (Rat.cast_le (K := ℝ)).mpr hs
        norm_num at hx
        exact hx
      have hc : 0 < A.scale*Cycle.signal/sigma :=
        div_pos (mul_pos A.scale_pos (by norm_num [Cycle.signal])) (by norm_num [sigma])
      have hp := mul_le_mul_of_nonneg_left hscore hc.le
      have hmax : A.scale*Cycle.signal/sigma*(cycleWordScore w i:ℝ)-cutoff ≤
          z i+2/10^22 := by
        linarith [le_max_left
          (A.scale*Cycle.signal/sigma*(cycleWordScore w i:ℝ)-cutoff) (0:ℝ),
          (abs_le.mp he).1]
      have hA : (3/8:ℝ) ≤ A.scale := A.amplitude_low
      norm_num [cycleAlpha,Cycle.signal,sigma,cutoff,clearance] at *
      nlinarith only [hp,hmax,hA]
    · rw [ite_eq_right hr] at hs
      have hzero : (cycleWordScore w i:ℝ)=0 := by exact_mod_cast hs
      rw [hzero] at he
      have hA : (3/8:ℝ) ≤ A.scale := A.amplitude_low
      norm_num [cycleAlpha,Cycle.signal,cutoff,sigma,clearance] at *
      nlinarith [(abs_le.mp he).2]

end Bank
end
end MindFormal.A695LogicPaper.Natural
