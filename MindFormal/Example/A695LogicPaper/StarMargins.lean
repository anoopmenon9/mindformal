import MindFormal.Example.A695LogicPaper.StarRead
import MindFormal.Tools.A695LogicPaper.WordDisplays

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators

def realDose (r : Fin 3) (w : Word) (i : Port) : ℝ := wordDose r w.list i

namespace Bank
variable {allow : ℝ} (A : Bank Star.generator Star.occupancy 1 allow)

def starAlpha (r : Fin 3) : ℝ := A.scale*Star.signal/sigma*(wordCut r : ℝ)

theorem star_alpha_bounds (r : Fin 3) :
    0 < A.starAlpha r ∧ A.starAlpha r < 1/1000 ∧
      6*clearance < A.starAlpha r := by
  have ha : (3/8:ℝ) ≤ A.scale := A.amplitude_low
  have hb : A.scale ≤ 1 := A.amplitude_high
  have hc : (0:ℝ) < (wordCut r : ℝ) := by exact_mod_cast (word_parameters r).1
  have hbounds : (7/100:ℝ) ≤ (wordCut r : ℝ) ∧ (wordCut r : ℝ) ≤ 1 := by
    fin_cases r <;> norm_num [wordCut]
  dsimp [starAlpha]
  norm_num [Star.signal,sigma,clearance] at *
  constructor
  · positivity
  · constructor <;> nlinarith

theorem score_cast (r : Fin 3) (w : Word) :
    starScore (realDose r w)=(wordScore r w.list : ℝ) := by
  simp only [starScore,realDose,wordScore,Rat.cast_div,Rat.cast_pow,Rat.cast_add,
    Rat.cast_one,Rat.cast_sum]

/-- All eighty-five physical words have strict full-pool margins. This
is a frozen read estimate; acquisition and native path errors are paid
by the event constructor rather than placed in these hypotheses. -/
theorem star_word_margins (r : Fin 3) (w : Word) (z : Port → ℝ)
    (hz : VectorQuery.field A.C.P.activity.σ A.C.P.activity.g A.C.G
      (CueRead.display A.C.P.activity.σ (realDose r w)) z=z)
    (hzb : ∀ i,0 ≤ z i ∧ z i ≤ 1-A.C.P.activity.g) :
    ∀ i,if wordRelation r w.list i then A.starAlpha r+2*clearance ≤ z i
      else z i+2*clearance ≤ A.starAlpha r := by
  have hword := word_margins r w
  have hd (i : Port) : 0 ≤ realDose r w i := by
    dsimp only [realDose]
    exact_mod_cast hword.1 i
  have hsum : ∑ i,realDose r w i ≤ 3 := by
    dsimp only [realDose]
    exact_mod_cast hword.2.1
  intro i
  by_cases hm : w.list.contains i
  · have hrel : wordRelation r w.list i := by
      unfold wordRelation star copy fading
      split_ifs <;> simp_all
    simp only [hrel,↓reduceIte]
    have hdi : (1/4:ℝ) ≤ realDose r w i := by
      have hh := hword.2.2.1 i
      rw [ite_eq_left hm] at hh
      dsimp only [realDose]
      have hx : (((1/4:ℚ):ℝ)) ≤ (wordDose r w.list i : ℝ) := Rat.cast_le.mpr hh
      norm_num at hx
      exact hx
    have hp := A.star_presented (realDose r w) hd hsum z hz hzb i hdi
    have ha := (A.star_alpha_bounds r).2.1
    norm_num [clearance] at *
    linarith
  · have hdi : realDose r w i=0 := by
      have hh := hword.2.2.1 i
      rw [ite_eq_right hm] at hh
      dsimp only [realDose]
      exact_mod_cast hh
    have he := A.star_frozen_error (realDose r w) hd z hz hzb i hdi
    rw [A.star_leading (realDose r w) hd i hdi,score_cast] at he
    have hcases := hword.2.2.2 i hm
    split_ifs with hr
    · rw [ite_eq_left hr] at hcases
      obtain ⟨hi,hscore⟩ := hcases
      rw [ite_eq_left hi] at he
      have hs : (wordCut r : ℝ)+(wordGap r : ℝ) ≤ (wordScore r w.list : ℝ) := by
        exact_mod_cast hscore
      have hg : (47/12100:ℝ) ≤ (wordGap r : ℝ) := by
        have hx : (((47/12100:ℚ):ℝ)) ≤ (wordGap r : ℝ) :=
          Rat.cast_le.mpr (word_parameters r).2.2
        norm_num at hx
        exact hx
      have hc : 0 < A.scale*Star.signal/sigma := by
        exact div_pos (mul_pos A.scale_pos (by norm_num [Star.signal])) (by norm_num [sigma])
      have hproduct := mul_le_mul_of_nonneg_left hs hc.le
      have hg' := mul_le_mul_of_nonneg_left hg hc.le
      have hA : (3/8:ℝ) ≤ A.scale := A.amplitude_low
      have hmax : A.scale*Star.signal/sigma*(wordScore r w.list : ℝ)-cutoff ≤
          z i+4/10^24 := by
        linarith [le_max_left
          (A.scale*Star.signal/sigma*(wordScore r w.list : ℝ)-cutoff) (0:ℝ),
          (abs_le.mp he).1]
      dsimp [starAlpha]
      norm_num [Star.signal,sigma,cutoff,clearance] at *
      nlinarith only [hproduct,hg',hA,hmax]
    · rw [ite_eq_right hr] at hcases
      rcases hcases with hs | hi
      · have hscore : (wordScore r w.list : ℝ) ≤
            (wordCut r : ℝ)-(wordGap r : ℝ) := by exact_mod_cast hs
        have hg : (47/12100:ℝ) ≤ (wordGap r : ℝ) := by
          have hx : (((47/12100:ℚ):ℝ)) ≤ (wordGap r : ℝ) :=
            Rat.cast_le.mpr (word_parameters r).2.2
          norm_num at hx
          exact hx
        have hc : 0 < A.scale*Star.signal/sigma := by
          exact div_pos (mul_pos A.scale_pos (by norm_num [Star.signal]))
            (by norm_num [sigma])
        have hproduct := mul_le_mul_of_nonneg_left hscore hc.le
        have hg' := mul_le_mul_of_nonneg_left hg hc.le
        have hA : (3/8:ℝ) ≤ A.scale := A.amplitude_low
        have hα := (A.star_alpha_bounds r).2.2
        split_ifs at he with hi
        · rcases max_cases (A.scale*Star.signal/sigma*(wordScore r w.list : ℝ)-cutoff)
            (0:ℝ) with ⟨hmax,_⟩ | ⟨hmax,_⟩
          · rw [hmax] at he
            dsimp [starAlpha] at *
            norm_num [Star.signal,sigma,cutoff,clearance] at *
            nlinarith [(abs_le.mp he).2]
          · rw [hmax] at he
            norm_num [clearance] at *
            linarith [(abs_le.mp he).2]
        · norm_num [cutoff,sigma] at he
          norm_num [clearance] at *
          linarith [(abs_le.mp he).2]
      · rw [ite_eq_right (by omega : ¬2 ≤ i.val)] at he
        norm_num [cutoff,sigma] at he
        have hα := (A.star_alpha_bounds r).2.2
        norm_num [clearance] at *
        linarith [(abs_le.mp he).2]

end Bank
end
end MindFormal.A695LogicPaper.Natural
