import MindFormal.Example.A695LearningValue.ConceptInitial

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Concept
noncomputable section
open Set
open scoped NNReal BigOperators

def residualEval (u : Fin 4 → ℝ) (s : State) (b : Fin 2) : ℝ :=
  (if b = 0 then u 2 else u 3) + ∑ j,
    (mindActivity s j - 2 * mindTrace s j ()) * mindValue s j b ()

def gainEval (u : Fin 4 → ℝ) (s : State) : ℝ :=
  1 + 2 * Saturation.ratio (|residualEval u s 0| + |residualEval u s 1|)

def lossEval (s : State) : ℝ :=
  (1 / 2) * mindTrace s 0 () * mindActivity s 0 + (1 / 2) * mindActivity s 0

def sourceEval (u : Fin 4 → ℝ) (s : State) : ℝ :=
  mindTrace s 0 () * ((1 / 2) *
    (drive (1 / 100) (u 0) 1 (mindValue s 0) -
      ∑ k ∈ Finset.univ.erase 0, mindRelation s 0 k * mindActivity s k) +
      (1 / 2) * mindActivity s 0)

theorem presence_rate_eval (s : State) (hs : PhysicalMindState s) (i : Fin 4) :
    assembledPresenceRate nativeData s i = mindActivity s i - mindTrace s i () := by
  simp only [assembledPresenceRate, Fintype.sum_unique]
  rw [native_presence_derivative _ (hs.2 i)]
  change (1 : ℝ) * nativeData.rate () * (mindActivity s i - mindTrace s i ()) = _
  rw [native_rate]
  ring

theorem residual_eval (u : Fin 4 → ℝ) (s : State) (hs : PhysicalMindState s) (b : Fin 2) :
    assembledResidual nativeData u s () b = residualEval u s b := by
  unfold assembledResidual
  rw [native_reward]
  simp only [presence_rate_eval s hs, native_presence, native_horizon, residualEval, div_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gain_eval (u : Fin 4 → ℝ) (s : State) (hs : PhysicalMindState s) :
    rowGain nativeData u s = gainEval u s := by
  simp only [rowGain, native_gain, Fintype.sum_unique, Fin.sum_univ_two,
    residual_eval u s hs, gainEval, Saturation.ratio]
  ring

theorem residualEval_continuous (u : Fin 4 → ℝ) (b : Fin 2) :
    Continuous (fun s ↦ residualEval u s b) := by
  unfold residualEval mindActivity mindTrace mindValue
  fun_prop

theorem gainEval_continuous (u : Fin 4 → ℝ) : Continuous (gainEval u) := by
  have hc := (residualEval_continuous u 0).abs.add (residualEval_continuous u 1).abs
  exact continuous_const.add (continuous_const.mul
    (hc.div (continuous_const.add hc) fun s ↦ ne_of_gt (by positivity)))

theorem lossEval_continuous : Continuous lossEval := by
  unfold lossEval mindActivity mindTrace
  fun_prop

theorem sourceEval_continuous (u : Fin 4 → ℝ) : Continuous (sourceEval u) := by
  have hd : Continuous (fun s : State ↦ drive (1 / 100) (u 0) 1 (mindValue s 0)) :=
    (drive_local (1 / 100)).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk (by fun_prop)))
  unfold sourceEval mindTrace mindActivity mindRelation
  fun_prop

theorem initial_evaluations (side : Fin 2) :
    gainEval (initialInput side) (start side) = (if side = 0 then 1 else 2) ∧
    lossEval (start side) = 1 ∧
    sourceEval (initialInput side) (start side) = (if side = 0 then 1 else 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← gain_eval _ _ (start_physical side), initial_gain]
  · norm_num [lossEval, mindTrace, mindActivity, start]
  · fin_cases side <;> norm_num [sourceEval, drive, valueMass, Saturation.magnitude,
      Saturation.ratio, initialInput, mindTrace, mindActivity, mindValue, mindRelation, start]

/-- Strict initial CC9.5 inequalities, including the negative-zeta branch,
persist in a fixed complete-state neighborhood. -/
def LocalCoefficients (p : State × State) : Prop :=
  9 / 10 < gainEval (initialInput 1) p.1 - gainEval (initialInput 0) p.2 ∧
  9 / 10 < sourceEval (initialInput 0) p.2 - lossEval p.2 * mindRelation p.2 0 0 ∧
  9 / 10 < sourceEval (initialInput 1) p.1 - sourceEval (initialInput 0) p.2 -
    (lossEval p.1 - lossEval p.2) * mindRelation p.2 0 0 ∧
  0 < gainEval (initialInput 1) p.1 ∧ gainEval (initialInput 1) p.1 < 3 ∧
  0 < gainEval (initialInput 1) p.1 * lossEval p.1 ∧
    gainEval (initialInput 1) p.1 * lossEval p.1 < 3

theorem coefficient_neighborhood : ∃ radius : ℝ, 0 < radius ∧
    ∀ p : State × State, ‖p - (start 1, start 0)‖ ≤ radius → LocalCoefficients p := by
  have hg1 := (gainEval_continuous (initialInput 1)).comp
    (continuous_fst : Continuous (Prod.fst : State × State → State))
  have hg0 := (gainEval_continuous (initialInput 0)).comp
    (continuous_snd : Continuous (Prod.snd : State × State → State))
  have hl1 := lossEval_continuous.comp (continuous_fst : Continuous (Prod.fst : State × State → State))
  have hl0 := lossEval_continuous.comp (continuous_snd : Continuous (Prod.snd : State × State → State))
  have hs1 := (sourceEval_continuous (initialInput 1)).comp
    (continuous_fst : Continuous (Prod.fst : State × State → State))
  have hs0 := (sourceEval_continuous (initialInput 0)).comp
    (continuous_snd : Continuous (Prod.snd : State × State → State))
  have hw0 : Continuous (fun p : State × State ↦ mindRelation p.2 0 0) := by
    unfold mindRelation
    fun_prop
  have hop : IsOpen {p : State × State | LocalCoefficients p} :=
    (isOpen_lt continuous_const (hg1.sub hg0)).inter
      ((isOpen_lt continuous_const (hs0.sub (hl0.mul hw0))).inter
        ((isOpen_lt continuous_const ((hs1.sub hs0).sub ((hl1.sub hl0).mul hw0))).inter
          ((isOpen_lt continuous_const hg1).inter
            ((isOpen_lt hg1 continuous_const).inter
              ((isOpen_lt continuous_const (hg1.mul hl1)).inter
                (isOpen_lt (hg1.mul hl1) continuous_const))))))
  have hp : LocalCoefficients (start 1, start 0) := by
    have h1 := initial_evaluations 1
    have h0 := initial_evaluations 0
    norm_num at h1 h0
    norm_num [LocalCoefficients, h1, h0, mindRelation, start]
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hop _ hp
  refine ⟨δ / 2, by positivity, fun p hp ↦ hb ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  linarith

end
end MindFormal.A695LearningValue.Concept
