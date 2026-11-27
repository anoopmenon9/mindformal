import MindFormal.Run.ScoreCorridor
import MindFormal.Tools.RetellingSeparation.ConvolutionLead
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- A finite sum retains every original reflection/noise allowance. -/
theorem activity_sum_upper {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (R : PhysicalGlobalData N n T Λ) (S : Finset (Fin N)) {t b c : ℝ} (ht : 0 ≤ t)
    (hb : ∀ u ∈ Icc (0 : ℝ) t, ∀ i ∈ S, |R.driver u.toNNReal (.inr (.inl i))| ≤ b)
    (hstart : (∑ i ∈ S, mindActivity (R.state 0) i) ≤ c)
    (hT : ∀ u ∈ Icc (0 : ℝ) t, (∑ i ∈ S, R.target i u) ≤ c) :
    (∑ i ∈ S,mindActivity (R.state t) i) ≤ c+2*S.card*b := by
  have hsum (K : Finset (Fin N)) :
      IntervalIntegrable (fun u ↦ ∑ i ∈ K,R.target i u) volume 0 t ∧
      expConv R.data.activity.ν (∑ i ∈ K,mindActivity (R.state 0) i)
        (fun u ↦ ∑ i ∈ K,R.target i u) t = ∑ i ∈ K,R.targetConv i t := by
    induction K using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      constructor
      · exact intervalIntegrable_const
      · simp [expConv]
    | @insert i K hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(R.target_integrable i ht).add ih.1,?_⟩
      rw [expConv_add_exact (R.target_integrable i ht) ih.1,ih.2]
      rfl
  have hmono := expConv_mono R.data.activity.ν_pos ht hstart (hsum S).1
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 t) hT
  rw [(hsum S).2,expConv_constant R.data.activity.ν_pos] at hmono
  have hnoise : (∑ i ∈ S,mindActivity (R.state t) i) ≤
      (∑ i ∈ S,R.targetConv i t)+2*S.card*b := by
    calc
      _ ≤ ∑ i ∈ S,(R.targetConv i t+2*b) := by
        apply Finset.sum_le_sum
        intro i hi
        have he := R.activity_near_targetConv i (fun u hu ↦ hb u hu i hi) t ⟨ht,le_rfl⟩
        linarith [(abs_le.mp he).2]
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  linarith

end
end MindFormal.RetellingSeparation
