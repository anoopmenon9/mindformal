import MindFormal.Example.UnconfinedLearning.Analytic
set_option linter.style.header false

/-! ST13's two physical reads: monotonicity, growth, and uniform Lipschitz
bounds, with the original positive attention read and signed action read. -/
namespace MindFormal.UnconfinedLearning
noncomputable section
open Set
open scoped NNReal

/-- Source attention read on the ambient real coordinates. -/
def attentionAmbient (z : ℝ × Values) : ℝ :=
  z.1+(Real.tanh (z.2 0 ())+Real.tanh (z.2 1 ()))/10

/-- Source action read on the ambient real coordinates. -/
def outputAmbient (z : ℝ × Values) : ℝ := z.2 0 ()-z.2 1 ()/2

theorem value_projection (b : Fin 2) :
    LipschitzWith 1 (fun z : ℝ × Values ↦ z.2 b ()) := by
  have hb : LipschitzWith 1 (fun z : ℝ × Values ↦ z.2 b) := by
    simpa [Function.comp_def] using
      (LipschitzWith.eval b).comp (LipschitzWith.prod_snd (α := ℝ) (β := Values))
  simpa [Function.comp_def] using (LipschitzWith.eval ()).comp hb

theorem attention_ambient_lipschitz : LipschitzWith (6/5) attentionAmbient := by
  have hv b := Saturation.tanh_lipschitz.comp (value_projection b)
  have h := LipschitzWith.prod_fst.add
    ((lipschitzWith_smul (β := ℝ) (1/10:ℝ)).comp ((hv 0).add (hv 1)))
  convert h using 1
  · norm_num
  · funext z; dsimp [attentionAmbient]; ring

theorem output_ambient_lipschitz : LipschitzWith (3/2) outputAmbient := by
  have h := (value_projection 0).sub
    ((lipschitzWith_smul (β := ℝ) (1/2:ℝ)).comp (value_projection 1))
  convert h using 1
  · norm_num
  · funext z; dsimp [outputAmbient]; ring

theorem attention_bounded (R : ℝ) : ∃ K : ℝ≥0,
    LipschitzOnWith K reads.attention {z | ‖z.val‖ ≤ R} :=
  ⟨6/5, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦
    attention_ambient_lipschitz.dist_le_mul x.val y.val⟩

theorem output_bounded (R : ℝ) : ∃ K : ℝ≥0,
    LipschitzOnWith K reads.output {z | ‖z.val‖ ≤ R} :=
  ⟨3/2, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦
    output_ambient_lipschitz.dist_le_mul x.val y.val⟩

theorem attention_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ z,
    |reads.attention z| ≤ K*(1+‖z.val‖) := by
  refine ⟨6/5, by norm_num, fun z ↦ ?_⟩
  have h := attention_ambient_lipschitz.norm_sub_le z.val 0
  have hz : attentionAmbient 0 = 0 := by simp [attentionAmbient]
  rw [hz, sub_zero, sub_zero] at h
  change |attentionAmbient z.val| ≤ _
  exact h.trans (by norm_num)

theorem output_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ z,
    |reads.output z| ≤ K*(1+‖z.val‖) := by
  refine ⟨3/2, by norm_num, fun z ↦ ?_⟩
  have h := output_ambient_lipschitz.norm_sub_le z.val 0
  have hz : outputAmbient 0 = 0 := by simp [outputAmbient]
  rw [hz, sub_zero, sub_zero] at h
  change |outputAmbient z.val| ≤ _
  exact h.trans (by norm_num)

theorem attention_value_monotone : ReadValueMonotone reads.attention := by
  intro b t
  left
  intro x v r s hrs
  have h := Saturation.tanh_strictMono.monotone hrs
  cases t
  fin_cases b <;> simp [reads] <;> linarith

theorem output_value_monotone : ReadValueMonotone reads.output := by
  intro b t
  cases t
  fin_cases b
  · left
    intro x v r s hrs
    simpa [reads] using hrs
  · right
    intro x v r s hrs
    simp [reads]
    linarith

end
end MindFormal.UnconfinedLearning
