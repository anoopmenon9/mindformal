import MindFormal.Example.A617Choice.FullTrainingPath
import MindFormal.Tools.A617Choice.TrainingMarkedFilters
import MindFormal.Tools.A617Choice.TrainingMarkedOccupation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open TrainingFamily
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d k : ℕ} (P : Parameters d)

theorem training_constants_nonneg {U D εA εκ X K V bx : ℝ}
    (hU : 0 ≤ U) (hD : 0 ≤ D) (hA : 0 ≤ εA)
    (hX : 0 ≤ X) (hK : 0 ≤ K) (hb : 0 ≤ bx)
    (hsat : (d + 3 : ℝ) * K * X < U * P.ε₀) :
    0 ≤ trainingDx P U D εA X K bx ∧ 0 ≤ trainingLip P U X ∧
      0 ≤ trainingGap P U D εA εκ X K V (trainingDx P U D εA X K bx) := by
  have hβ := P.base.β_pos.le
  have hβ' : 0 ≤ 1 - P.base.β := sub_nonneg.mpr P.base.β_lt_one.le
  have hm := P.base.m_pos.le
  have hε := P.ε₀_pos.le
  have hL := P.L_pos.le
  have hF := P.εF_pos.le
  have hM := P.εM_pos.le
  have hdp := P.dp_pos.le
  have hσ := P.base.activity.σ_pos.le
  have hAb : 0 ≤ 1 - P.base.activity.g := sub_nonneg.mpr P.base.activity.g_lt_one.le
  have hdx : 0 ≤ trainingDx P U D εA X K bx := by
    have hden := sub_pos.mpr hsat
    unfold trainingDx
    positivity
  refine ⟨hdx, ?_, ?_⟩
  · exact (by unfold trainingLip; positivity : 0 ≤ trainingLip P U X)
  · apply le_trans _ (le_max_left _ _)
    unfold trainingGW trainingFW trainingExtra trainingDriveMax
    positivity

def model (U : ℝ) (cue : Fin k → Fin d) (reward : Fin 2 → Fin k → ℝ) :
    Training.Marked.Model d k := ⟨P.block U, cue, reward⟩

theorem marked_affine (U : ℝ) (cue : Fin k → Fin d)
    (reward : Fin 2 → Fin k → ℝ) (world : ℝ → Fin k) (hm : Measurable world)
    (t : ℝ) (ht : 0 ≤ t) (v : Slow d → ℝ) :
    (P.model U cue reward).forcePath P.base.activity.ν (1 - P.base.activity.g) world t -
      (P.model U cue reward).coefficientPath P.base.activity.ν
        (1 - P.base.activity.g) world t *ᵥ v =
      P.baselineWriter U (fun b _ ↦ reward b (world t)) (cue (world t))
        (fun i ↦ baselineX P.base.activity.ν (1 - P.base.activity.g)
          (fun s ↦ cue (world s)) i t)
        (fun i ↦ baselineR P.base.activity.ν P.base.rate (1 - P.base.activity.g)
          (fun s ↦ cue (world s)) i t) v := by
  have hm' (a : Fin k) : MeasurableSet {s | world s = a} :=
    (measurableSet_singleton a).preimage hm
  change (fun c ↦ (Training.Marked.force (P.block U) cue reward c).eval (world t)
      (fun a ↦ baselineX P.base.activity.ν (1 - P.base.activity.g) world a t)
      (fun a ↦ baselineR P.base.activity.ν P.base.rate (1 - P.base.activity.g) world a t)) -
    (fun c l ↦ (Training.Marked.coefficient (P.block U) cue c l).eval (world t)
      (fun a ↦ baselineX P.base.activity.ν (1 - P.base.activity.g) world a t)
      (fun a ↦ baselineR P.base.activity.ν P.base.rate (1 - P.base.activity.g) world a t)) *ᵥ v = _
  rw [Training.Marked.affine_identity]
  have hx : Training.Marked.project cue
      (fun a ↦ baselineX P.base.activity.ν (1 - P.base.activity.g) world a t) =
      (fun i ↦ baselineX P.base.activity.ν (1 - P.base.activity.g)
        (fun s ↦ cue (world s)) i t) := by
    funext i
    exact Training.Marked.project_baselineX cue world hm' _ _ _ i
  have hr : Training.Marked.project cue
      (fun a ↦ baselineR P.base.activity.ν P.base.rate (1 - P.base.activity.g) world a t) =
      (fun i ↦ baselineR P.base.activity.ν P.base.rate (1 - P.base.activity.g)
        (fun s ↦ cue (world s)) i t) := by
    funext i
    exact Training.Marked.project_baselineR cue world hm' _ _ _ _ ht i
  rw [hx, hr]
  funext c
  rcases c with ⟨i, j⟩ | ⟨i, b⟩ <;>
    simp only [block, Training.Block.rowRate, Training.Block.unitParameters,
      SlowParameters.affineWriter, baselineWriter, relationWriter, valueWriter]
  all_goals ring

variable (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
  (hdata : G.data = P.data) (hzero : G.state 0 = 0)
include hdata hzero

/-- Full native RT1.12 along a stopped interval. Its cue, primary-delivery
and return bounds are primitive input bounds; the slow cap is closed later.
Native focus and every signed writer continue throughout. -/
theorem training_drift_distance {T U D εA εκ X K V bx : ℝ}
    (hU : 0 ≤ U) (hD : 0 ≤ D) (hA : 0 ≤ εA)
    (hX0 : 0 ≤ X) (hK : 0 ≤ K) (hV : 0 ≤ V) (hb : 0 ≤ bx)
    (hX : 1 - P.base.activity.g + 2 * bx ≤ X)
    (hsat : (d + 3 : ℝ) * K * X < U * P.ε₀)
    (cue : Fin k → Fin d) (world : ℝ → Fin k) (hm : Measurable world)
    (reward : Fin 2 → Fin k → ℝ)
    (hdose : ∀ b a, |reward b a| ≤ D)
    (hin : ∀ s ∈ Icc 0 T, G.input s ((cue (world s)).castAdd 3) = U ∧
      (∀ i, i ≠ (cue (world s)).castAdd 3 →
        G.input s i ≤ εA + (if i ∈ primarySet d then P.dp * D else 0)) ∧
      ∀ b, |G.input s (primaryPort d b) / P.dp - reward b (world s)| ≤ εκ)
    (hW : ∀ s ∈ Icc 0 T, ∀ i j, |mindRelation (G.state s) i j| ≤ K)
    (hnoise : ∀ s ∈ Icc 0 T, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (t : ℝ) (ht : t ∈ Icc 0 T) (yb : Slow d → ℝ)
    (hWb : ∀ i j, |yb (.inl (i, j))| ≤ K)
    (hvb : ∀ i b, |yb (.inr (i, b))| ≤ V)
    (hbranch : ∀ i, 0 ≤ yb (.inr (i, 0)) ∧ yb (.inr (i, 0)) ≤ P.L) :
    ‖slowDrift P (G.state t) (G.input t) (G.pulse t) -
      ((P.model U cue reward).forcePath P.base.activity.ν (1 - P.base.activity.g) world t -
        (P.model U cue reward).coefficientPath P.base.activity.ν (1 - P.base.activity.g) world t
          *ᵥ yb)‖ ≤
      trainingLip P U X * ‖slowState (G.state t) - yb‖ +
        trainingGap P U D εA εκ X K V (trainingDx P U D εA X K bx) := by
  have hc := training_constants_nonneg P (εκ := εκ) (V := V) hU hD hA hX0 hK hb hsat
  have hAb : 0 ≤ 1 - P.base.activity.g := sub_nonneg.mpr P.base.activity.g_lt_one.le
  have hmfull (i : Fin (d + 3)) : MeasurableSet {s | (cue (world s)).castAdd 3 = i} :=
    (measurableSet_singleton i).preimage ((measurable_of_countable (fun a ↦ (cue a).castAdd
      3)).comp hm)
  have he := training_baseline_errors P G hdata hzero hD hA hX0 hK hb hX hsat
    (fun s ↦ cue (world s)) ((measurable_of_countable cue).comp hm) (fun s hs ↦ ⟨(hin s
      hs).1, (hin s hs).2.1⟩) hW hnoise t ht
  have hcaps := native_zero_activity_caps G hzero hb (by simpa only [hdata, data_activity]
    using hX) hnoise t ht
  let xb := fun i ↦ baselineX P.base.activity.ν (1 - P.base.activity.g) (fun s ↦ cue (world s)) i t
  let rb := fun i ↦ baselineR P.base.activity.ν P.base.rate (1 - P.base.activity.g) (fun s ↦ cue
    (world s)) i t
  have hxb (i : Fin (d + 3)) : |expand xb i| ≤ 1 - P.base.activity.g := by
    have hh := baselineX_bounds P.base.activity.ν_pos hAb ht.1
      (fun s ↦ (cue (world s)).castAdd 3) hmfull i
    rw [baselineX_expand] at hh
    exact (abs_of_nonneg hh.1).trans_le hh.2
  have hrb (i : Fin (d + 3)) : |expand rb i| ≤ 1 - P.base.activity.g := by
    have hh := baselineR_bounds P.base.activity.ν_pos P.base.rate_pos hAb ht.1
      (fun s ↦ (cue (world s)).castAdd 3) hmfull i
    rw [baselineR_expand] at hh
    exact (abs_of_nonneg hh.1).trans_le hh.2
  have hxd (i : Fin (d + 3)) : |mindActivity (G.state t) i - expand xb i| ≤
      trainingDx P U D εA X K bx := by
    simpa only [baselineX_expand] using (he i).1
  have hrd (i : Fin (d + 3)) : |mindTrace (G.state t) i () - expand rb i| ≤
      trainingDx P U D εA X K bx := by
    simpa only [baselineR_expand] using (he i).2
  rw [P.marked_affine U cue reward world hm t ht.1]
  exact training_pointwise P hU hD hA hX0 hK hV hc.1
    (G.state t) (G.realPath t).property
    (fun i ↦ (abs_of_nonneg (hcaps i).1.1).trans_le (hcaps i).1.2)
    (fun i ↦ (abs_of_nonneg (hcaps i).2.1).trans_le (hcaps i).2.2)
    (hW t ht) (G.input t) (G.pulse t) (G.input_nonneg t) (G.pulse_mem t)
    (fun b _ ↦ reward b (world t)) (cue (world t)) (hin t ht).1 (hin t ht).2.1 (fun b ↦ hdose b
      (world t))
    (hin t ht).2.2 xb rb hxb hrb hxd hrd yb hWb hvb hbranch

end
end MindFormal.A617Choice.FullTraining.Parameters
