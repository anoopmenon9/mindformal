import MindFormal.Example.Overlap.MainBank
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Exact active-branch equilibrium certificate from 05.10 (11)--(14).
This does not assume finite-time attainment of the equilibria. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set

def reducedS (A P : ℝ) : ℝ := (A+11/10)/P-3/25
def sharedActivity (A P : ℝ) : ℝ := (reducedS A P-(3/50)*P)/(P-2)
def poolEquation (A k P : ℝ) : ℝ := P-(1+A+11/10)-2*reducedS A P-2*k*sharedActivity A P

theorem shared_numerator_positive {A P : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (hP : P ∈ Icc (7/2 : ℝ) (43/10)) :
    0 < reducedS A P-(3/50)*P := by
  have hp : 0 < P := by linarith [hP.1]
  have hd : (41/86 : ℝ) ≤ (A+11/10)/P := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [hA.1,hP.2]
  unfold reducedS
  linarith [hP.2]

theorem pool_equation_strictMono {A k : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (hk : 0 ≤ k) :
    StrictMonoOn (poolEquation A k) (Icc (7/2 : ℝ) (43/10)) := by
  intro P hP Q hQ hPQ
  have hp : 0 < P := by linarith [hP.1]
  have hq : 0 < Q := by linarith [hQ.1]
  have hp2 : 0 < P-2 := by linarith [hP.1]
  have hq2 : 0 < Q-2 := by linarith [hQ.1]
  have hS : reducedS A Q < reducedS A P := by
    unfold reducedS
    apply sub_lt_sub_right
    apply (div_lt_div_iff₀ hq hp).mpr
    nlinarith [hA.1]
  have hN : reducedS A Q-(3/50)*Q < reducedS A P-(3/50)*P := by linarith
  have hshared : sharedActivity A Q < sharedActivity A P := by
    unfold sharedActivity
    exact ((div_lt_div_iff_of_pos_right hq2).mpr hN).trans
      (div_lt_div_of_pos_left (shared_numerator_positive hA hP) hp2 (by linarith : P-2 < Q-2))
  have hm := mul_le_mul_of_nonneg_left hshared.le (show 0 ≤ 2*k by positivity)
  unfold poolEquation
  linarith

theorem pool_equation_continuous {A k : ℝ} :
    ContinuousOn (poolEquation A k) (Icc (7/2 : ℝ) (43/10)) := by
  have hS : ContinuousOn (reducedS A) (Icc (7/2 : ℝ) (43/10)) := by
    apply (continuousOn_const.div continuousOn_id (fun P hP ↦ by change P ≠ 0; linarith [hP.1])).sub continuousOn_const
  have hh : ContinuousOn (sharedActivity A) (Icc (7/2 : ℝ) (43/10)) :=
    (hS.sub (continuousOn_const.mul continuousOn_id)).div
      (continuousOn_id.sub continuousOn_const) (fun P hP ↦ by linarith [hP.1])
  exact ((continuousOn_id.sub continuousOn_const).sub (continuousOn_const.mul hS)).sub
    (continuousOn_const.mul hh)

theorem pool_equation_bracket {A k : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (hk : k ∈ Icc (0 : ℝ) 2) :
    poolEquation A k (7/2) < 0 ∧ 0 < poolEquation A k (43/10) := by
  have hleft : 0 < sharedActivity A (7/2) :=
    div_pos (shared_numerator_positive hA ⟨le_rfl,by norm_num⟩) (by norm_num)
  have hright : 0 < sharedActivity A (43/10) :=
    div_pos (shared_numerator_positive hA ⟨by norm_num,le_rfl⟩) (by norm_num)
  have hm : 0 ≤ 2*k*sharedActivity A (7/2) :=
    mul_nonneg (mul_nonneg (by norm_num) hk.1) hleft.le
  have hs : reducedS A (43/10) ≤ 2/5 := by
    unfold reducedS
    norm_num
    linarith [hA.2]
  have hh : sharedActivity A (43/10) ≤ 7/100 := by
    unfold sharedActivity
    norm_num
    linarith
  have hkh : 2*k*sharedActivity A (43/10) ≤ 4*(7/100) := by
    exact mul_le_mul (by linarith [hk.2]) hh hright.le (by norm_num)
  constructor
  · unfold poolEquation reducedS
    norm_num at *
    nlinarith [hA.1]
  · unfold poolEquation
    linarith [hA.2]

theorem equilibrium_pool_exists_unique {A k : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (hk : k ∈ Icc (0 : ℝ) 2) :
    ∃! P : ℝ, P ∈ Icc (7/2 : ℝ) (43/10) ∧ poolEquation A k P = 0 := by
  have hb := pool_equation_bracket hA hk
  obtain ⟨P,hP,hF⟩ := intermediate_value_Icc (by norm_num : (7/2 : ℝ) ≤ 43/10)
    pool_equation_continuous ⟨hb.1.le,hb.2.le⟩
  refine ⟨P,⟨hP,hF⟩,fun Q hQ ↦ ?_⟩
  exact (pool_equation_strictMono hA hk.1).injOn hQ.1 hP (hQ.2.trans hF.symm)

def testAmplitudeQ (i : Fin 4) : ℚ := (95+4*(i.val : ℚ))/100
def testAmplitude (i : Fin 4) : ℝ := testAmplitudeQ i
theorem amplitude_bounds (i : Fin 4) : testAmplitude i ∈ Icc (19/20 : ℝ) (107/100) := by
  fin_cases i <;> norm_num [testAmplitude,testAmplitudeQ]

theorem threshold_pool_bounds (i : Fin 4) : testAmplitude i/(251/1000) ∈ Icc (7/2 : ℝ) (43/10) ∧
    testAmplitude i/(249/1000) ∈ Icc (7/2 : ℝ) (43/10) := by
  fin_cases i <;> norm_num [testAmplitude,testAmplitudeQ]

theorem pass_table (i : Fin 4) (k : Fin 3) (h : k.val < i.val) :
    0 < poolEquation (testAmplitude i) k.val (testAmplitude i/(251/1000)) := by
  fin_cases i <;> fin_cases k <;>
    norm_num [poolEquation,sharedActivity,reducedS,testAmplitude,testAmplitudeQ] at *

theorem fail_table (i : Fin 4) (k : Fin 3) (h : i.val ≤ k.val) :
    poolEquation (testAmplitude i) k.val (testAmplitude i/(249/1000)) < 0 := by
  fin_cases i <;> fin_cases k <;>
    norm_num [poolEquation,sharedActivity,reducedS,testAmplitude,testAmplitudeQ] at *

end
end MindFormal.OverlapSource
