import MindFormal.Example.A641Awareness.ParameterFamily
import MindFormal.Tools.BrownianTubeSupport
import MindFormal.Run.RestartedActivity

set_option linter.style.header false

namespace MindFormal.CompanionTransactions.FocusPersistence
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open A641Awareness.ParameterFamily

def parameters : Parameters :=
  ⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, 100⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complete admitted native run starts focus at awareness 100.
No other coordinate, writer or original noise is held fixed. -/
def run (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :=
  global parameters G hG 100 1 0 0 ω

theorem pulse (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    (run G hG ω).pulse (1/2) 0 = 1 := by
  exact congrFun (initial_pulse parameters G hG 100 1 0 0 (by norm_num [parameters])
    (by norm_num) ω (by constructor <;> norm_num)) 0

/-- A positive-probability original Brownian tube makes activity fall
strictly below awareness before the already-issued unit pulse expires. -/
theorem unaware_positive (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    0 < G.μ {ω | mindActivity ((run G hG ω).state (1/2)) 0 < 100 ∧
      (run G hG ω).pulse (1/2) 0 = 1} := by
  have hp := BrownianTube.brownian_translatedTube (G.isBrownian (.inr (.inl 0)))
    (fun _ => 0) continuous_const rfl (1/2) (ε := 1) (by norm_num)
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_fields parameters G hG 100 1 0 0,
    (G.isBrownian (.inr (.inl 0))).eval_zero_ae_eq_zero] with ω hw hz htube
  refine ⟨?_, pulse G hG ω⟩
  let R := run G hG ω
  have hd (t : ℝ≥0) : R.driver t (.inr (.inl 0)) = G.brownian (.inr (.inl 0)) t ω := by
    rw [show R.driver t = ((constantNoise parameters).noise G).driver.path t ω from hw.1 t]
    simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise,
      constantNoise, mind, parameters, UnconfinedLearning.mind]
  have henc := R.activity_from_bounds 0 (a := 0) (t := 1/2) (lo := 0) (hi := 1)
    (b := 1) le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (fun t _ => ⟨(R.target_bounds 0 t).1,
      (R.target_bounds 0 t).2.le.trans (by linarith [R.data.activity.g_pos])⟩)
    (fun t ht => by
      rw [hd, hd, Real.toNNReal_zero, hz, sub_zero]
      simpa only [sub_zero] using
        (htube t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)).le)
  have hstart : mindActivity (R.state 0) 0 = 100 := by
    rw [show R.state 0 = (start 100 1 0 0).val from
      global_start parameters G hG 100 1 0 0 ω]
    rfl
  have he : Real.exp (-(1/2:ℝ)) ≤ 2/3 := by
    have h := Real.add_one_le_exp (1/2 : ℝ)
    rw [Real.exp_neg]
    rw [← one_div]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  rw [hstart] at henc
  norm_num only [referenceActivity, show R.data.activity.ν = 1 from rfl,
    sub_zero, one_mul, neg_one_mul, show (100:ℝ)-1=99 by norm_num,
    show (2:ℝ)*1=2 by norm_num] at henc
  change mindActivity (R.state (1/2)) 0 < 100
  linarith [henc.2]

end
end MindFormal.CompanionTransactions.FocusPersistence
