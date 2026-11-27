import MindFormal.Example.A695GamesRoles.FocalInputs

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped BigOperators

theorem forecast_bounds (arm : Bool) : forecast arm ∈ Icc (1/10 : ℝ) (9/10) := by
  cases arm <;> norm_num [forecast]

private theorem prediction_side {P J q cue : ℝ}
    (hP : P ∈ Icc (99 : ℝ) 10000) (hq : q ∈ Icc (1/10 : ℝ) (9/10))
    (hc : cue ∈ Icc (1/200 : ℝ) 2) (he : |J-20*q*cue| ≤ 19*tiny) :
    (1/10000000 : ℝ) ≤ J/P-1/10000000000 := by
  have hj : (9/1000 : ℝ) ≤ J := by
    have hh := (abs_le.mp he).1
    have hm := mul_le_mul_of_nonneg_left hc.1 (by linarith [hq.1] : 0 ≤ q)
    have hm' := mul_le_mul_of_nonneg_right hq.1 (by norm_num : (0 : ℝ) ≤ 1/200)
    norm_num [tiny] at hh
    nlinarith
  have hp : 0 < P := by linarith [hP.1]
  have hh : (1/10000000 : ℝ)+1/10000000000 ≤ J/P := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [hP.2]
  linarith

variable (G : SharpPath 7 2 Unit Unit) {K : ℕ} {epsilon : ℝ} {arm : Bool}
    (he : 0 < epsilon) (hd : G.data=nativeData 0 K epsilon he)

include hd in
theorem prediction_target_bounds {t : ℝ}
    (hP : actualPool G t ∈ Icc (99 : ℝ) 10000)
    (hc : mindActivity (G.state t) 4 ∈ Icc (1/200 : ℝ) 2)
    (hJ : ∀ i : Fin 7,i.val < 5 →
      |actualInput G t i-max (queryRaw arm (mindActivity (G.state t)) i) 0| ≤ 19*tiny) :
    ((1/10000000 : ℝ) ≤ G.target 2 t ∧ (1/10000000 : ℝ) ≤ G.target 3 t) ∧
      G.target 2 t+G.target 3 t ≤ 42/100 ∧
      |(1-forecast arm)*G.target 2 t-forecast arm*G.target 3 t+
        (1-2*forecast arm)*(1/10000000000)| ≤ 100*tiny := by
  let p := forecast arm
  let cue := mindActivity (G.state t) 4
  have hp := forecast_bounds arm
  have hq : 1-p ∈ Icc (1/10 : ℝ) (9/10) := by dsimp [p]; constructor <;> linarith [hp.1,hp.2]
  have hr2 : 0 ≤ 20*p*cue := by
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hp.1])) (by linarith [hc.1])
  have hr3 : 0 ≤ 20*(1-p)*cue := by
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hq.1])) (by linarith [hc.1])
  have h2 := hJ 2 (by norm_num)
  have h3 := hJ 3 (by norm_num)
  norm_num [queryRaw,queryDrive,queryLinks] at h2 h3
  change |actualInput G t 2-max (20*p*cue) 0| ≤ _ at h2
  change |actualInput G t 3-max (20*(1-p)*cue) 0| ≤ _ at h3
  rw [max_eq_left hr2] at h2
  rw [max_eq_left hr3] at h3
  have hs2 := prediction_side hP hp hc h2
  have hs3 := prediction_side hP hq hc h3
  have hg : G.data.activity.g=1/10000000000 := by
    rw [hd,(native_parameters 0 K epsilon he).2.2.1]
  have ht2 : G.target 2 t=actualInput G t 2/actualPool G t-1/10000000000 := by
    change max (actualInput G t 2/actualPool G t-G.data.activity.g) 0=_
    rw [hg,max_eq_left (by linarith : 0 ≤ actualInput G t 2/actualPool G t-1/10000000000)]
  have ht3 : G.target 3 t=actualInput G t 3/actualPool G t-1/10000000000 := by
    change max (actualInput G t 3/actualPool G t-G.data.activity.g) 0=_
    rw [hg,max_eq_left (by linarith : 0 ≤ actualInput G t 3/actualPool G t-1/10000000000)]
  refine ⟨⟨by rwa [ht2],by rwa [ht3]⟩,?_,?_⟩
  · have hsum : actualInput G t 2+actualInput G t 3 ≤ 41 := by
      have ha := (abs_le.mp h2).2
      have hb := (abs_le.mp h3).2
      have hc2 : cue ≤ 2 := hc.2
      norm_num [tiny] at ha hb
      nlinarith
    rw [ht2,ht3]
    have hfrac : (actualInput G t 2+actualInput G t 3)/actualPool G t ≤ 42/100 := by
      apply (div_le_iff₀ (actualPool_positive G t)).mpr
      nlinarith [hP.1]
    rw [add_div] at hfrac
    linarith
  · have heq : (1-p)*G.target 2 t-p*G.target 3 t+(1-2*p)*(1/10000000000)=
        ((1-p)*(actualInput G t 2-20*p*cue)-p*(actualInput G t 3-20*(1-p)*cue))/
          actualPool G t := by rw [ht2,ht3]; ring
    change |(1-p)*G.target 2 t-p*G.target 3 t+(1-2*p)*(1/10000000000)| ≤ _
    rw [heq,abs_div,abs_of_pos (actualPool_positive G t)]
    apply (div_le_iff₀ (actualPool_positive G t)).mpr
    have hnum : |(1-p)*(actualInput G t 2-20*p*cue)-p*(actualInput G t 3-20*(1-p)*cue)| ≤
        38*tiny := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [hq.1] : 0 ≤ 1-p),
        abs_of_nonneg (by exact (by norm_num : (0 : ℝ) ≤ 1/10).trans hp.1 : 0 ≤ p)]
      have ha := mul_le_mul_of_nonneg_left h2 (by linarith [hq.1] : 0 ≤ 1-p)
      have hb := mul_le_mul_of_nonneg_left h3 (by exact (by norm_num : (0 : ℝ) ≤ 1/10).trans hp.1 : 0 ≤ p)
      norm_num [tiny] at *
      nlinarith
    have hsmall : 0 ≤ tiny := by norm_num [tiny]
    nlinarith [hP.1]

end
end MindFormal.A695GamesRoles.Learner
