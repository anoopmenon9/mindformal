import MindFormal.Chapters.Ch11.PendingPolicy
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory DescribedChoice
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The attained completion time telescopes the original returned phase
waits. Every refractory, checking and handling phase in the policy is counted. -/
theorem pending_policy_time (E : StateExperiment Ω N n T Λ J) (M : ℕ)
    (H : ℕ → ℝ≥0) {dr : MindDriftData (Fin N) n T Λ}
    (R : ∀ k,Ω → LearningReference dr (H k))
    (lo hi : ∀ k,HorizonTime (H k : ℝ)) (e : ℕ → ℝ)
    (policy : Ω → (k : ℕ) → (Fin k → ActionSlot (Fin N)) → Set (Fin N))
    (ω : Ω) (hdone : ∀ k < M,E.pendingPhaseRecord H R lo hi e policy k ω) :
    (queryCutValue E M ω : ℝ) ∈ Icc
      (∑ k ∈ Finset.range M,(lo k : ℝ)) (∑ k ∈ Finset.range M,(hi k : ℝ)) := by
  have ht : ∀ k ≤ M,(queryCutValue E k ω : ℝ) ∈ Icc
      (∑ j ∈ Finset.range k,(lo j : ℝ)) (∑ j ∈ Finset.range k,(hi j : ℝ)) := by
    intro k
    induction k with
    | zero => intro _; simp [queryCutValue]
    | succ k ih =>
      intro hk
      have hp := ih (Nat.le_of_succ_le hk)
      obtain ⟨_,t,ht,i,_,he,_⟩ := hdone k (Nat.lt_of_succ_le hk)
      have hn := queryCut_next E E.horizon k he
      have hv : (queryCutValue E (k+1) ω : ℝ)=(queryCutValue E k ω : ℝ)+t := by
        rw [hn.2.1,Real.coe_toNNReal _ hn.1]
      have hl : (lo k : ℝ) ≤ t := ht.1
      have hu : (t : ℝ) ≤ hi k := ht.2
      rw [hv,Finset.sum_range_succ,Finset.sum_range_succ]
      constructor <;> linarith [hp.1,hp.2]
  exact ht M le_rfl

end
end MindFormal.StateExperiment
