import MindFormal.Chapters.Ch13.ProspectFeedback
import MindFormal.Chapters.Ch13.ProspectDirections
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.Judgment
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- PF1.5's complete value-history, separate rates, signed reads, and
actual focus-to-drive-to-II route, uniformly for either semantic recipient. -/
theorem vector_value_routes
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (ht : 0 ≤ t) :
    (∀ i b a,
      let G := E.supportHistory ω
      (G.v t i b a-G.v 0 i b a =
        (∫ s in (0:ℝ)..t, G.p s i*G.data.η b*
          G.data.response (fun b' ↦ G.data.reward (G.input s) b'+
            ∑ j, (G.dp s j-G.p s j/G.data.τ a)*G.v s j b' a) b)+
          G.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))) ∧
      (G.dp t i = ∑ l, G.data.presenceDerivative (G.r t i) l*
        G.data.rate l*(G.x t i-G.r t i l))) ∧
    (∀ v : Fin n → T → ℝ, E.mind.drive 0 0 v=0) ∧
    (∀ (u q : ℝ) (v w : Fin n → T → ℝ), 0 ≤ u →
      q ∈ ({0,1} : Set ℝ) → (∀ b a, |v b a| ≤ |w b a|) →
      E.mind.drive u q v ≤ E.mind.drive u q w) ∧
    ReadValueMonotone E.mind.reads.attention ∧
    ReadValueMonotone E.mind.reads.output ∧
    (∀ (H : ℝ≥0) (k : ℕ),
      let G := E.supportHistory ω
    let S := (G.native H true).search k
    (∀ t i, S.event=some (t,i) ↔ (G.native H true).release k ≤ t ∧ t ≤ H ∧
      0 ≤ G.reads.guards true (G.realPath t) i ∧
      (∀ s, (G.native H true).release k ≤ s → s<t →
        ∀ j, G.reads.guards true (G.realPath s) j<0) ∧
      (∀ j, 0 ≤ G.reads.guards true (G.realPath t) j →
        G.reads.scores true (G.realPath t) j ≤ G.reads.scores true (G.realPath t) i) ∧
      (∀ j, 0 ≤ G.reads.guards true (G.realPath t) j →
        G.reads.scores true (G.realPath t) j=G.reads.scores true (G.realPath t) i → i ≤ j)) ∧
    (∀ t j, G.pulse t j=0 →
      let u := G.input t
      let q := G.pulse t
      let s := G.state t
      let q' := Function.update q j 1
      let z := assembledInputs E.mind.drift u q s
      let z' := assembledInputs E.mind.drift u q' s
      let de := E.mind.drive (u j) 1 (mindValue s j)-E.mind.drive (u j) 0 (mindValue s j)
      0<de ∧ 0 ≤ z' j-z j ∧
      pool E.mind.activity.σ z'=pool E.mind.activity.σ z+(z' j-z j) ∧
      normalizedTarget E.mind.activity.σ E.mind.activity.g z j ≤
        normalizedTarget E.mind.activity.σ E.mind.activity.g z' j ∧
      (∀ i, i ≠ j → normalizedTarget E.mind.activity.σ E.mind.activity.g z' i ≤
        normalizedTarget E.mind.activity.σ E.mind.activity.g z i) ∧
      (∀ h, assembledDrift E.mind.drift u q' s (.inl (j,h))-
        assembledDrift E.mind.drift u q s (.inl (j,h))=
          currentGain E.mind.drift u s*(1-E.mind.β)*E.mind.presence (mindTrace s h)*de) ∧
      (∀ i h, i ≠ j → assembledDrift E.mind.drift u q' s (.inl (i,h))=
        assembledDrift E.mind.drift u q s (.inl (i,h))))) := by
  refine ⟨?_, E.admission.drive_zero, ?_,
    E.admission.attention_value_monotone, E.admission.output_value_monotone, ?_⟩
  · intro i b a
    exact Judgment.value_accounting_own E ω t ht i b a
  · intro u q v w hu hq hmag
    exact Prospect.magnitude_drive E.mind E.admission u q v w hu hq hmag
  · intro H k
    exact Prospect.native_focus_directions E ω H k

end
end MindFormal.Judgment
