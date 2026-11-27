import MindFormal.Example.A640Arithmetic.Answers
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Arithmetic
noncomputable section
open Set MeasureTheory TaskPreparations
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Correctness is fixed by the sum and the gap before the native
comparison. Port 4 is the prepared five-cent code; port 3 is ten. -/
theorem arithmetic_key {bat ball : ℝ} (hs : bat+ball=110) (hd : bat-ball=100) :
    ball=5 ∧ bat=105 ∧ ¬(ball=10) := by
  constructor
  · linarith
  constructor <;> linarith

/-- MT18.1's complete moving arithmetic mind, high commitment bar.
The bound pays all 88 nontrace scalar innovations and actual returns. -/
@[clause "19.53" 1]
theorem result_19_53_1_L646 (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) :
    let E := ordinaryExperiment (3/2) (4/25) (1/10) (by norm_num) G hG
    1-fullFailure 8 ≤ G.μ.real {ω | (E.supportRecord 10 false 0 ω).2=Sum.inl 4} := by
  have hm := checking_good_margins (by norm_num : (21/200:ℝ) ≤ (3/2)*(1/10))
  apply ordinary_answer_probability (3/2) (4/25) (by norm_num) (1/10) (by norm_num)
    G hG 4 (Or.inr rfl) 10 (by norm_num)
  · norm_num only [Rat.cast_div,Rat.cast_ofNat]
    convert hm.1 using 1 <;> norm_num [checkingRef,conclusion]
  · intro t ht j hj ho
    have he : j=3 := ho.resolve_right hj
    subst j
    norm_num only [Rat.cast_div,Rat.cast_ofNat]
    convert hm.2.2 t ht using 1 <;> norm_num [checkingRef,lure]

/-- Lowering only the commitment bar admits the prepared ten-cent
answer by time 1, while the five-cent rival is excluded until then. -/
@[clause "19.53" 2]
theorem result_19_53_2_L646 (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) :
    let E := ordinaryExperiment (3/2) (1/10) (1/10) (by norm_num) G hG
    ∃ good : Set Ω, MeasurableSet good ∧ 1-fullFailure 8 ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∃ t ∈ Icc (0:ℝ) 1, E.supportRecord 10 false 0 ω=(t,Sum.inl 3) := by
  apply ordinary_first_answer (3/2) (1/10) (by norm_num) (1/10) (by norm_num)
    G hG 3 (Or.inl rfl) 1 (by norm_num)
  · have hh := (by norm_num : (1/10:ℝ)+1/1000000 < 1268/10000).trans trained_low_margins.1
    convert hh using 1 <;> norm_num [checkingRef,lure]
  · intro t ht j hj ho
    have he : j=4 := ho.resolve_left hj
    subst j
    convert trained_low_margins.2.2 t ht using 1 <;> norm_num [checkingRef,conclusion]

/-- The balanced weaker preparation retains both writers and the
same high bar, and emits ten rather than acquiring a route by waiting. -/
@[clause "19.53" 3]
theorem result_19_53_3_L646 (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) :
    let E := ordinaryExperiment (1/5) (4/25) (1/10) (by norm_num) G hG
    1-fullFailure 8 ≤ G.μ.real {ω | (E.supportRecord 10 false 0 ω).2=Sum.inl 3} := by
  have hm := weak_margins (by norm_num : (1/5:ℝ)*(1/10) ∈ Icc 0 (2/100))
  apply ordinary_answer_probability (1/5) (4/25) (by norm_num) (1/10) (by norm_num)
    G hG 3 (Or.inl rfl) 10 (by norm_num)
  · have hh := (by norm_num : (4/25:ℝ)+1/1000000 < 20004/100000).trans hm.1
    convert hh using 1 <;> norm_num [checkingRef,lure]
  · intro t ht j hj ho
    have he : j=4 := ho.resolve_left hj
    subst j
    norm_num only [Rat.cast_div,Rat.cast_ofNat]
    convert hm.2 t ht using 1 <;> norm_num [checkingRef,conclusion]

/-- The trained matrix and bar stay fixed. Nine input units move
from h to z, with the full external input sum unchanged. -/
@[clause "19.53" 4]
theorem result_19_53_4_L646 (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) :
    let E := ordinaryExperiment (3/2) (4/25) (1/100) (by norm_num) G hG
    (∑ i : Fin 8, checkingCoreInput (1/100) i)=
      (∑ i : Fin 8, checkingCoreInput (1/10) i) ∧
    1-fullFailure 8 ≤ G.μ.real {ω | (E.supportRecord 10 false 0 ω).2=Sum.inl 3} := by
  constructor
  · rw [checking_input_sum,checking_input_sum]
  apply ordinary_answer_probability (3/2) (4/25) (by norm_num) (1/100) (by norm_num)
    G hG 3 (Or.inl rfl) 10 (by norm_num)
  · have hh := (by norm_num : (4/25:ℝ)+1/1000000 < 20503/100000).trans budget_margins.1
    convert hh using 1 <;> norm_num [checkingRef,lure]
  · intro t ht j hj ho
    have he : j=4 := ho.resolve_left hj
    subst j
    have hh := (budget_margins.2 t ht).trans (by norm_num : (75/1000:ℝ)<4/25-1/1000000)
    convert hh using 1 <;> norm_num [checkingRef,conclusion]

end
end MindFormal.A640Arithmetic
