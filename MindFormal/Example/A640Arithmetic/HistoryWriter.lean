import MindFormal.Example.A640Arithmetic.HistoryTeaching

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} {taught : Bool} (C : Corridor G taught)
include C

theorem input_bounds {t : ℝ} (ht : t∈Icc (0:ℝ) 111) (i : Fin 8) :
    G.input t i∈Icc (0:ℝ) (164/tiny) := by
  obtain ⟨mark,hm⟩ := C.input t ht
  have hb := bonus_bounds 6 checkingCode checking_code mark i
  rw [hm]
  change baseline taught t i+bonus 6 checkingCode mark i∈Icc (0:ℝ) _
  constructor
  · exact add_nonneg (baseline_nonnegative taught t i) hb.1
  · have hh := baseline_bound taught t i
    have he : 163/tiny+2*tiny^2 ≤ 164/tiny := by norm_num [tiny]
    linarith

/-- The only order-one teaching term is the incoming external drive.
The full recurrent predictor and binding writer remain in this remainder. -/
theorem relation_remainder {t : ℝ} (ht : t∈Icc (0:ℝ) 111) (i j : Fin 8) :
    |assembledDrift sourceMind.drift (G.input t) (G.pulse t) (G.state t) (.inl (i,j))-
      (1/2)*mindTrace (G.state t) j ()*G.input t i*
        sourceMind.drift.gain (fun a b ↦ |assembledResidual sourceMind.drift (G.input t) (G.state t) a b|)| ≤
          3000000*tiny := by
  let d := sourceMind.drift
  let s := G.state t
  let u := G.input t
  let q := G.pulse t
  let M := d.gain (fun a b ↦ |assembledResidual d u s a b|)
  have heps := tiny_pos
  have hr : |mindTrace s j ()| ≤ 2 := by
    rw [abs_of_nonneg (C.trace t ht j).1]
    exact (C.trace t ht j).2
  have hx : |mindActivity s i| ≤ 1001/1000 := by
    rw [abs_of_nonneg (C.activity t ht i).1]
    exact (C.activity t ht i).2
  have hD : |d.drive (u i) (q i) (mindValue s i)-u i| ≤ 329 := by
    have hu := C.input_bounds ht i
    have hh := drive_bounds hu.1 (G.pulse_mem t i) (mindValue s i)
    change |drive (u i) (q i) (mindValue s i)-u i| ≤ _
    rw [abs_of_nonneg (by linarith [hh.1])]
    have hm := mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ 2*tiny by positivity)
    norm_num [tiny] at hh hm
    linarith
  have hpred := C.prediction ht i
  have hW := C.relation_coordinate ht i j
  have hg : |M| ≤ 2*tiny := gain s u
  have ha : |(1/2)*mindTrace s j ()*(d.drive (u i) (q i) (mindValue s i)-u i-
      ∑ k,mindRelation s i k*mindActivity s k)| ≤ 1000329 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤1/2))
      ((abs_sub _ _).trans (add_le_add hD hpred)) (abs_nonneg _) (by norm_num)
    norm_num at hh
    exact hh
  have hb : |(1/2)*mindActivity s i*(mindTrace s j ()-mindRelation s i j)| ≤ 61000 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤1/2))
      ((abs_sub _ _).trans (add_le_add hr hW)) (abs_nonneg _) (by norm_num)
    norm_num at hh
    linarith
  have hh := mul_le_mul ((abs_add_le _ _).trans (add_le_add ha hb)) hg
    (abs_nonneg _) (by norm_num)
  change |(_+_)*_-(1/2)*_*_*_| ≤ _
  rw [History.beta,History.presence]
  norm_num only [show (1-(1/2:ℝ))=1/2 by norm_num]
  rw [show ((1/2)*mindTrace s j ()*(d.drive (u i) (q i) (mindValue s i)-
      ∑ k,mindRelation s i k*mindActivity s k)+(1/2)*mindActivity s i*
      (mindTrace s j ()-mindRelation s i j))*M-(1/2)*mindTrace s j ()*u i*M=
    ((1/2)*mindTrace s j ()*(d.drive (u i) (q i) (mindValue s i)-u i-
      ∑ k,mindRelation s i k*mindActivity s k)+(1/2)*mindActivity s i*
      (mindTrace s j ()-mindRelation s i j))*M by ring,abs_mul]
  nlinarith

theorem teaching_input {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (i : Fin 8) :
    (i=2 → G.input t i=(if taught then 325/(2*tiny) else 0)) ∧
      (i≠2 → 0 ≤ G.input t i ∧ G.input t i ≤ 2*tiny) := by
  have ht' : t∈Icc (0:ℝ) 111 := ⟨ht.1,by linarith [ht.2]⟩
  constructor
  · intro hi
    subst i
    rw [C.core ht' 2 (by norm_num)]
    simp [baseline,ht.2]
  · intro hi
    refine ⟨(C.input_bounds ht' i).1,?_⟩
    obtain ⟨mark,hm⟩ := C.input t ht'
    have hb := bonus_bounds 6 checkingCode checking_code mark i
    have hbase : baseline taught t i ≤ tiny := by
      fin_cases i <;> first | exact False.elim (hi rfl) | norm_num [baseline,ht.2,tiny]
    rw [hm]
    change baseline taught t i+bonus 6 checkingCode mark i ≤ _
    have he : 2*tiny^2 ≤ tiny := by norm_num [tiny]
    linarith

end Corridor
end
end MindFormal.A640Arithmetic.History
