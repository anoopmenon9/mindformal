import MindFormal.Example.A695LogicPaper.PairRead
import MindFormal.Example.A695LogicPaper.NaturalWorld
import MindFormal.Tools.A695LogicPaper.PairWords

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators

namespace Bank
variable {allow : ℝ} (A : Bank Pair.generator Pair.occupancy 100000000 allow)

def pairAlpha (r : Fin 3) : ℝ := A.scale*Pair.signal/sigma*(pairCut r:ℝ)

theorem pair_alpha_bounds (r : Fin 3) :
    0 < A.pairAlpha r ∧ A.pairAlpha r < 1/1000 ∧ 6*clearance < A.pairAlpha r := by
  have ha : (3/8:ℝ) ≤ A.scale := A.amplitude_low
  have hb : A.scale ≤ 1 := A.amplitude_high
  have hc : (0:ℝ) < (pairCut r:ℝ) := by exact_mod_cast (pair_parameters r).1
  have hbounds : (3333/100000000:ℝ) ≤ (pairCut r:ℝ) ∧ (pairCut r:ℝ) ≤ 1 := by
    fin_cases r <;> norm_num [pairCut]
  dsimp [pairAlpha]
  norm_num [Pair.signal,sigma,clearance] at *
  constructor
  · positivity
  · constructor <;> nlinarith

theorem pair_score_cast (w : Word) (i : Port) :
    pairScore (realDose 0 w) i=(pairWordScore w i:ℝ) := by
  simp only [pairScore,realDose,pairWordScore,Rat.cast_div,Rat.cast_pow,Rat.cast_add,
    Rat.cast_one,Rat.cast_sum]

/-- The same acquired pairs support either classical closure or the
crowded-pair table. All strict gaps pay the full acquired row error. -/
theorem pair_word_margins (r : Fin 3) (w : Word) (z : Port → ℝ)
    (hz : VectorQuery.field A.C.P.activity.σ A.C.P.activity.g A.C.G
      (CueRead.display A.C.P.activity.σ (realDose 0 w)) z=z)
    (hzb : ∀ i,0 ≤ z i ∧ z i ≤ 1-A.C.P.activity.g) :
    ∀ i,if pairRelation r w.list i then A.pairAlpha r+2*clearance ≤ z i
      else z i+2*clearance ≤ A.pairAlpha r := by
  have hword := word_margins 0 w
  have hd (i : Port) : 0 ≤ realDose 0 w i := by
    dsimp only [realDose]
    exact_mod_cast hword.1 i
  have hsum : ∑ i,realDose 0 w i ≤ 3 := by
    dsimp only [realDose]
    exact_mod_cast hword.2.1
  intro i
  by_cases hm : w.list.contains i
  · have hrel := pair_extensive r w i hm
    simp only [hrel,↓reduceIte]
    have hdi : (1/4:ℝ) ≤ realDose 0 w i := by
      have hh := hword.2.2.1 i
      rw [ite_eq_left hm] at hh
      dsimp only [realDose]
      have hx : (((1/4:ℚ):ℝ)) ≤ (wordDose 0 w.list i:ℝ) := Rat.cast_le.mpr hh
      norm_num at hx
      exact hx
    have hp := A.pair_presented (realDose 0 w) hd hsum z hz hzb i hdi
    have ha := (A.pair_alpha_bounds r).2.1
    norm_num [clearance] at *
    linarith
  · have hdi : realDose 0 w i=0 := by
      have hh := hword.2.2.1 i
      rw [ite_eq_right hm] at hh
      dsimp only [realDose]
      exact_mod_cast hh
    have he := A.pair_frozen_error (realDose 0 w) hd z hz hzb i hdi
    rw [A.pair_leading (realDose 0 w) hd i hdi,pair_score_cast] at he
    have hs := pair_word_scores r w i hm
    have hc : 0 < A.scale*Pair.signal/sigma :=
      div_pos (mul_pos A.scale_pos (by norm_num [Pair.signal])) (by norm_num [sigma])
    have hg : (3333/100000000:ℝ) ≤ (pairGap r:ℝ) := by
      have hx := (Rat.cast_le (K := ℝ)).mpr (pair_parameters r).2.2
      norm_num at hx
      exact hx
    have hgap := mul_le_mul_of_nonneg_left hg hc.le
    have hA : (3/8:ℝ) ≤ A.scale := A.amplitude_low
    split_ifs with hr
    · rw [ite_eq_left hr] at hs
      have hscore : (pairCut r:ℝ)+(pairGap r:ℝ) ≤ (pairWordScore w i:ℝ) := by
        exact_mod_cast hs
      have hp := mul_le_mul_of_nonneg_left hscore hc.le
      have hmax : A.scale*Pair.signal/sigma*(pairWordScore w i:ℝ)-cutoff ≤
          z i+4/10^24 := by
        linarith [le_max_left
          (A.scale*Pair.signal/sigma*(pairWordScore w i:ℝ)-cutoff) (0:ℝ),
          (abs_le.mp he).1]
      norm_num [pairAlpha,Pair.signal,sigma,cutoff,clearance] at *
      nlinarith only [hp,hmax,hgap,hA]
    · rw [ite_eq_right hr] at hs
      have hscore : (pairWordScore w i:ℝ) ≤ (pairCut r:ℝ)-(pairGap r:ℝ) := by
        exact_mod_cast hs
      have hp := mul_le_mul_of_nonneg_left hscore hc.le
      rcases max_cases (A.scale*Pair.signal/sigma*(pairWordScore w i:ℝ)-cutoff) (0:ℝ)
        with ⟨hmax,_⟩ | ⟨hmax,_⟩
      · rw [hmax] at he
        norm_num [pairAlpha,Pair.signal,sigma,cutoff,clearance] at *
        nlinarith [(abs_le.mp he).2]
      · rw [hmax] at he
        have hα := (A.pair_alpha_bounds r).2.2
        norm_num [clearance] at *
        linarith [(abs_le.mp he).2]

end Bank
end
end MindFormal.A695LogicPaper.Natural
