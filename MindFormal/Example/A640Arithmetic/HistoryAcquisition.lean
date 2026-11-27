import MindFormal.Example.A640Arithmetic.HistoryWriter
import MindFormal.Run.A640Arithmetic.Window

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def teachingSlope (taught : Bool) (i j : Fin 8) : ℝ :=
  if taught ∧ i=2 ∧ j=1 then 130 else 0

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} {taught : Bool} (C : Corridor G taught)
include C

theorem teaching_main {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (i j : Fin 8) :
    |(1/2)*mindTrace (G.state t) j ()*G.input t i*
      sourceMind.drift.gain (fun a b ↦ |assembledResidual sourceMind.drift (G.input t) (G.state t) a b|)-
      teachingSlope taught i j| ≤ 33000000*tiny := by
  have ht' : t∈Icc (0:ℝ) 111 := ⟨ht.1,by linarith [ht.2]⟩
  let r := mindTrace (G.state t) j ()
  let u := G.input t i
  let M := sourceMind.drift.gain
    (fun a b ↦ |assembledResidual sourceMind.drift (G.input t) (G.state t) a b|)
  have hr : |r| ≤ 2 := by rw [abs_of_nonneg (C.trace t ht' j).1];exact (C.trace t ht' j).2
  have hM : |M| ≤ 2*tiny := gain _ _
  have heps := tiny_pos
  by_cases hi : i=2
  · have hu : u=(if taught then 325/(2*tiny) else 0) := (C.teaching_input ht i).1 hi
    cases hb : taught
    · have hu0 : u=0 := by simpa only [hb,Bool.false_eq_true,ite_false] using hu
      change |(1/2)*r*u*M-teachingSlope false i j| ≤ _
      rw [hu0]
      simp only [mul_zero,zero_mul,teachingSlope,Bool.false_eq_true,false_and,ite_false,sub_zero,abs_zero]
      positivity
    · have hu1 : u=325/(2*tiny) := by simpa only [hb,ite_true] using hu
      by_cases hj : j=1
      · have htrace : |r-1| ≤ 2*tiny := by simpa only [r,hj,ite_true] using C.teaching_trace ht j
        have hgain : |M-(8/5)*tiny| ≤ 400000*tiny^2 := C.teaching_gain ht'
        have hprod : |r*M-(8/5)*tiny| ≤ 400004*tiny^2 := by
          rw [show r*M-(8/5)*tiny=(r-1)*M+(M-(8/5)*tiny) by ring]
          have hh := (abs_add_le _ _).trans (add_le_add
            (show |(r-1)*M| ≤ (2*tiny)*(2*tiny) by
              rw [abs_mul];exact mul_le_mul htrace hM (abs_nonneg _) (by positivity)) hgain)
          nlinarith
        change |(1/2)*r*u*M-teachingSlope true i j| ≤ _
        simp only [teachingSlope,hi,hj,and_self,ite_true]
        rw [hu1,show (1/2)*r*(325/(2*tiny))*M-130=
          ((325/(4*tiny)))*(r*M-(8/5)*tiny) by field_simp;ring,abs_mul,
          abs_of_pos (show 0 < (325:ℝ)/(4*tiny) by positivity)]
        exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans (by norm_num [tiny])
      · have htrace : |r| ≤ 2*tiny := by simpa only [r,hj,ite_false,sub_zero] using C.teaching_trace ht j
        have hh := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htrace
          (by norm_num : (0:ℝ)≤1/2)) (show |u| ≤ 325/(2*tiny) by
            rw [hu1,abs_of_pos (by positivity)] ) (abs_nonneg _) (by positivity)) hM
              (abs_nonneg _) (by positivity)
        change |(1/2)*r*u*M-teachingSlope true i j| ≤ _
        simp only [teachingSlope,hj,and_false,ite_false,sub_zero,abs_mul,
          abs_of_pos (by norm_num : (0:ℝ)<1/2)]
        norm_num [tiny] at hh ⊢
        linarith
  · have hu := (C.teaching_input ht i).2 hi
    have hh := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr
      (by norm_num : (0:ℝ)≤1/2)) (show |u| ≤ 2*tiny by rw [abs_of_nonneg hu.1];exact hu.2)
        (abs_nonneg _) (by positivity)) hM (abs_nonneg _) (by positivity)
    change |(1/2)*r*u*M-teachingSlope taught i j| ≤ _
    simp only [teachingSlope,hi,false_and,and_false,ite_false,sub_zero,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    norm_num [tiny] at hh ⊢
    linarith

theorem teaching_field {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (i j : Fin 8) :
    |assembledDrift sourceMind.drift (G.input t) (G.pulse t) (G.state t) (.inl (i,j))-
      teachingSlope taught i j| ≤ 100000000*tiny := by
  have hr := C.relation_remainder (t:=t) ⟨ht.1,by linarith [ht.2]⟩ i j
  have hm := C.teaching_main ht i j
  have hh := (abs_sub_le (assembledDrift sourceMind.drift (G.input t) (G.pulse t) (G.state t) (.inl (i,j)))
    ((1/2)*mindTrace (G.state t) j ()*G.input t i*
      sourceMind.drift.gain (fun a b ↦ |assembledResidual sourceMind.drift (G.input t) (G.state t) a b|))
        (teachingSlope taught i j)).trans (add_le_add hr hm)
  nlinarith [tiny_pos]

/-- Acquisition is a consequence of the complete original writer and
original innovation, from one common bank; no endpoint link is assigned. -/
theorem teaching_links {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (i j : Fin 8) :
    |mindRelation (G.state t) i j-(links i j : ℝ)-teachingSlope taught i j*t| ≤
      200000000*tiny := by
  have hh := coordinate_affine G (.inl (i,j)) rfl le_rfl ht.1
    (by simpa only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] using
      C.noise t ⟨ht.1,by linarith [ht.2]⟩ (.inl (i,j))) (fun r hr ↦ by
        rw [C.data]
        exact C.teaching_field ⟨hr.1.le,by linarith [hr.2,ht.2]⟩ i j)
  change |mindRelation (G.state t) i j-mindRelation (G.state 0) i j-
    teachingSlope taught i j*(t-0)| ≤ _ at hh
  rw [C.initial] at hh
  change |mindRelation (G.state t) i j-(links i j : ℝ)-teachingSlope taught i j*(t-0)| ≤ _ at hh
  norm_num only [sub_zero] at hh
  have hmul := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 100000000*tiny by norm_num [tiny])
  nlinarith [tiny_pos]

theorem acquired_link :
    |mindRelation (G.state 1) 2 1-(if taught then 150 else 20)| ≤ 200000000*tiny := by
  have hh := C.teaching_links (t:=1) (by norm_num) 2 1
  have he : mindRelation (G.state 1) 2 1-(if taught then 150 else 20)=
      mindRelation (G.state 1) 2 1-(links 2 1 : ℝ)-teachingSlope taught 2 1*1 := by
    cases taught
    · norm_num [links,teachingSlope]
    · norm_num [links,teachingSlope]
      ring
  rw [he]
  exact hh

end Corridor
end
end MindFormal.A640Arithmetic.History
