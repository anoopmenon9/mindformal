import MindFormal.Chapters.Ch07Concepts.A695LearningValue.ConceptPaths

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Concept
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

def relation00 (s : State) : ℝ := mindRelation s 0 0
def stateWriter (side : Fin 2) (s : State) : ℝ :=
  gainEval (initialInput side) s * (sourceEval (initialInput side) s - lossEval s * relation00 s)
def difference (p : State × State) : ℝ := relation00 p.1 - relation00 p.2
def damping (p : State × State) : ℝ := gainEval (initialInput 1) p.1 * lossEval p.1
def forcing (p : State × State) : ℝ :=
  (gainEval (initialInput 1) p.1 - gainEval (initialInput 0) p.2) *
      (sourceEval (initialInput 0) p.2 - lossEval p.2 * relation00 p.2) +
    gainEval (initialInput 1) p.1 *
      (sourceEval (initialInput 1) p.1 - sourceEval (initialInput 0) p.2 -
        (lossEval p.1 - lossEval p.2) * relation00 p.2)

theorem relation00_continuous : Continuous relation00 := by
  unfold relation00 mindRelation
  fun_prop

theorem stateWriter_continuous (side : Fin 2) : Continuous (stateWriter side) :=
  (gainEval_continuous _).mul ((sourceEval_continuous _).sub
    (lossEval_continuous.mul relation00_continuous))

theorem damping_continuous : Continuous damping :=
  ((gainEval_continuous _).comp continuous_fst).mul
    (lossEval_continuous.comp continuous_fst)

theorem forcing_continuous : Continuous forcing := by
  have hg1 := (gainEval_continuous (initialInput 1)).comp
    (continuous_fst : Continuous (Prod.fst : State × State → State))
  have hg0 := (gainEval_continuous (initialInput 0)).comp
    (continuous_snd : Continuous (Prod.snd : State × State → State))
  have hs1 := (sourceEval_continuous (initialInput 1)).comp
    (continuous_fst : Continuous (Prod.fst : State × State → State))
  have hs0 := (sourceEval_continuous (initialInput 0)).comp
    (continuous_snd : Continuous (Prod.snd : State × State → State))
  have hl1 := lossEval_continuous.comp
    (continuous_fst : Continuous (Prod.fst : State × State → State))
  have hl0 := lossEval_continuous.comp
    (continuous_snd : Continuous (Prod.snd : State × State → State))
  have hw := relation00_continuous.comp
    (continuous_snd : Continuous (Prod.snd : State × State → State))
  exact ((hg1.sub hg0).mul (hs0.sub (hl0.mul hw))).add
    (hg1.mul ((hs1.sub hs0).sub ((hl1.sub hl0).mul hw)))

theorem writer_difference (p : State × State) :
    stateWriter 1 p.1 - stateWriter 0 p.2 = forcing p - damping p * difference p := by
  unfold stateWriter forcing damping difference
  ring

theorem local_bounds {p : State × State} (hp : LocalCoefficients p) :
    0 ≤ damping p ∧ damping p ≤ 3 ∧ (81 / 100 : ℝ) ≤ forcing p := by
  rcases hp with ⟨hg, hf, hu, hpos, _, hdpos, hdmax⟩
  refine ⟨hdpos.le, hdmax.le, ?_⟩
  have hb : (81 / 100 : ℝ) ≤
      (gainEval (initialInput 1) p.1 - gainEval (initialInput 0) p.2) *
        (sourceEval (initialInput 0) p.2 - lossEval p.2 * relation00 p.2) := by
    have hh := mul_le_mul hg.le hf.le (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by linarith : 0 ≤ gainEval (initialInput 1) p.1 - gainEval (initialInput 0) p.2)
    norm_num only [mul_self_div_self] at hh
    simpa only [relation00] using hh
  have hu0 : 0 ≤ sourceEval (initialInput 1) p.1 - sourceEval (initialInput 0) p.2 -
      (lossEval p.1 - lossEval p.2) * relation00 p.2 := by
    dsimp only [relation00]
    linarith
  exact le_trans hb (le_add_of_nonneg_right (mul_nonneg hpos.le hu0))

theorem initial_writer_difference : stateWriter 1 (start 1) - stateWriter 0 (start 0) = 3 := by
  have h1 := initial_evaluations 1
  have h0 := initial_evaluations 0
  norm_num at h1 h0
  norm_num [stateWriter, relation00, mindRelation, start, h1, h0]

def lowerEndpoint (t : ℝ) : ℝ :=
  (81 / 100) * ((1 - Real.exp (-(3 * t))) / 3) - 2 * t ^ 2

theorem lowerEndpoint_derivative : HasDerivAt lowerEndpoint (81 / 100) 0 := by
  have he := (((hasDerivAt_id (0 : ℝ)).const_mul 3).neg).exp
  have hh := ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub he).div_const 3).const_mul (81 / 100)).sub
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 2)
  convert hh using 1
  · funext t
    rfl
  · norm_num

theorem lowerEndpoint_clamped (H : ℝ) :
    ((9 / 10 : ℝ) * (9 / 10) - 3 * max (-(9 / 10 : ℝ)) 0) *
      Concepts.L79.decayIntegral 3 H - 2 * H ^ 2 = lowerEndpoint H := by
  norm_num [lowerEndpoint, Concepts.L79.decayIntegral]

theorem lowerEndpoint_error {t : ℝ} (ht : t ∈ Icc 0 (1 / 8)) :
    |lowerEndpoint t - (81 / 100) * t| ≤ (443 / 100) * t ^ 2 := by
  rcases ht with ⟨ht0, ht1⟩
  have he := Real.abs_exp_sub_one_sub_id_le
    (x := -(3 * t)) (by rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ 3 * t)]; linarith)
  rcases abs_le.mp he with ⟨he0, he1⟩
  unfold lowerEndpoint
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg t]

theorem lowerEndpoint_positive {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 8) : 0 < lowerEndpoint t := by
  have he := (abs_le.mp (lowerEndpoint_error ⟨ht0.le, ht⟩)).1
  have hp : 0 < t * ((81 / 100 : ℝ) - (443 / 100) * t) :=
    mul_pos ht0 (by linarith)
  nlinarith only [he, hp]

end
end MindFormal.A695LearningValue.Concept
