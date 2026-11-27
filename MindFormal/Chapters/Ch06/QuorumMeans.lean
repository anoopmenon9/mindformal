import MindFormal.Chapters.Ch06.Quorum
import MindFormal.Run.LearningRun
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- SF1 SF14: uncensored first simultaneous-quorum time on the actual
constructed global path. An empty set of attaining times gives infinity. -/
def actualQuorumWait (C : LearningRun Ω N n T Λ J 𝒩) (members : Finset (Fin N))
    (m : ℕ) (need : ℝ) (z : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : m ≤ (members.filter
    (fun i ↦ need ≤ C.coordinate z (.inr (.inl i)) t)).card), (t : ℝ≥0∞)

/-- SF1 SF13--SF14 finite part: a raised reference quorum at the fixed
deadline proves actual simultaneous quorum by that deadline, hence the
uncensored first-quorum time is no later. This is not a mean assertion and
uses the constructed continuing-learning error, not individual past hits. -/
theorem live_SF1_wait_finite (C : LearningRun Ω N n T Λ J 𝒩)
    (members : Finset (Fin N)) (m : ℕ) {need finish : ℝ}
    (ht : finish ∈ Icc 0 (C.horizon : ℝ))
    (referenceQuorumMargin : ∀ z ∈ C.good,
      m ≤ (members.filter (fun i ↦
        need+C.control.error ≤ C.refCoordinate z (.inr (.inl i)) finish)).card) :
    ∀ z ∈ C.good, actualQuorumWait C members m need z ≤ ENNReal.ofReal finish := by
  intro z hz
  have hc : m ≤ (members.filter
      (fun i ↦ need ≤ C.coordinate z (.inr (.inl i)) finish)).card := by
    apply (referenceQuorumMargin z hz).trans
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    have hd := (abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl i)) finish ht)).1
    exact ⟨hi.1,by linarith [hi.2]⟩
  have hfinish : 0 ≤ finish := ht.1
  let finishTime : NNReal := ⟨finish,hfinish⟩
  have htime : (finishTime : ENNReal) = ENNReal.ofReal finish := by
    change ENNReal.ofNNReal finishTime = ENNReal.ofReal (finishTime : ℝ)
    simp
  rw [← htime]
  exact iInf_le_of_le finishTime (iInf_le_of_le hc le_rfl)

/-- SF1 SF14 unrestricted mean, separate from finite quorum: the source
global conditional block-tail construction must provide AE completion and
the stated L2/second-moment bound. These are explicit supplied tail/UI
hypotheses, not consequences of a finite corridor. The named
conditionalBlockTailConstruction is the missing fresh-increment/retention
step when using the folded-Gaussian block argument. With it, a raised
reference quorum by finish yields actual mean <= finish+M*sqrt(epsilon).
This is the UI consequence, not the sharper source Delta/q residual formula. -/
theorem live_SF1_mean (C : LearningRun Ω N n T Λ J 𝒩)
    (members : Finset (Fin N)) (m : ℕ) {need finish M : ℝ}
    (ht : finish ∈ Icc 0 (C.horizon : ℝ)) (hM : 0 ≤ M)
    (referenceQuorumMargin : ∀ z ∈ C.good,
      m ≤ (members.filter (fun i ↦
        need+C.control.error ≤ C.refCoordinate z (.inr (.inl i)) finish)).card)
    (conditionalBlockTailConstruction :
      (∀ᵐ z ∂C.data.μ, actualQuorumWait C members m need z ≠ ∞) ∧
      MemLp (fun z ↦ (actualQuorumWait C members m need z).toReal) 2 C.data.μ ∧
      (∫ z, (actualQuorumWait C members m need z).toReal^2 ∂C.data.μ) ≤ M^2) :
    (∫ z, (actualQuorumWait C members m need z).toReal ∂C.data.μ) ≤
      finish+M*Real.sqrt C.control.failure ∧
      ∀ᵐ z ∂C.data.μ, actualQuorumWait C members m need z ≠ ∞ := by
  refine ⟨?_,conditionalBlockTailConstruction.1⟩
  apply (live_window_mean C.data.μ C.good (learningRun_good_spec C).1
    (fun z ↦ (actualQuorumWait C members m need z).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) conditionalBlockTailConstruction.2.1
    (L := 0) le_rfl ht.1 hM conditionalBlockTailConstruction.2.2
    (learningRun_good_spec C).2.2 ?_).2
  intro z hz
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top)
    (live_SF1_wait_finite C members m ht referenceQuorumMargin z hz)
  simpa only [ENNReal.toReal_ofReal ht.1] using h

end
end MindFormal
