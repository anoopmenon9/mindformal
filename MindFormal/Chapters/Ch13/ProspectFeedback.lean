import MindFormal.Chapters.Ch13.ProspectFields
import MindFormal.Chapters.Ch15.Directions
import MindFormal.Equations.NativeComparison
import MindFormal.Run.WorldProcess
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.Prospect
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
attribute [local instance] Classical.decEq

/-- The focus recipient and time use the actual native search. At a pulse
onset, substitution into the complete drive, pool and writers gives the
conditional local direction, without choosing its recipient externally. -/
theorem native_focus_directions (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (H : ℝ≥0) (k : ℕ) :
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
        assembledDrift E.mind.drift u q s (.inl (i,h)))) := by
  intro G S
  constructor
  · intro t i
    exact native_event_iff S i
  · intro t j hq
    have h := attention_pulse_change E.admission (G.input t) (G.pulse t) (G.state t) j
      (G.input_nonneg t j) hq
    rcases h with ⟨hde,hz,_,hp,_,_,ht,hrt,hw,hrw⟩
    exact ⟨hde,hz,hp,ht,hrt,hw,hrw⟩

/-- Actual acts enter the declared causal world's strict-past input. The
resulting full prediction reference and the returned primary-channel change
are substituted into III, retaining the current complete vector bank.
These identities assert no unspecified future feedback direction. -/
theorem action_return_substitution (E : StateExperiment Ω N n T Λ J) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0,
      let G := E.supportHistory ω
      let returned := strictPastInput E.world.world t
        ((G.toFinite t).coupledHistory false).val ω
      G.input t=returned ∧
      assembledInputs E.mind.drift (G.input t) (G.pulse t) (G.state t)=
        assembledInputs E.mind.drift returned (G.pulse t) (G.state t) ∧
      assembledDrift E.mind.drift (G.input t) (G.pulse t) (G.state t)=
        assembledDrift E.mind.drift returned (G.pulse t) (G.state t) ∧
      (∀ a b, assembledResidual E.mind.drift (G.input t) (G.state t) a b=
        E.mind.drift.reward returned b-predictionReference E.mind.drift (G.state t) a b) ∧
      (∀ i b a (u' : Fin N → ℝ),
        assembledDrift E.mind.drift u' (G.pulse t) (G.state t) (.inr (.inr (.inl (i,b,a))))-
          assembledDrift E.mind.drift returned (G.pulse t) (G.state t) (.inr (.inr (.inl (i,b,a))))=
        G.p t i*E.mind.η b*
          (E.mind.response (fun b' ↦ assembledResidual E.mind.drift returned (G.state t) a b'+
            (E.mind.drift.reward u' b'-E.mind.drift.reward returned b')) b-
          E.mind.response (assembledResidual E.mind.drift returned (G.state t) a) b)) := by
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω
  intro t G returned
  have he := constructed_input_formula E.own.data.toPhysicalNoiseData t ω
  rw [ite_eq_left hω] at he
  change G.input t=returned at he
  refine ⟨he,by rw [he],by rw [he],?_,?_⟩
  · intro a b
    rw [← he]
    have h : ∀ i : Fin N, assembledResidual E.mind.drift (G.input t) (G.state t) a b=
        E.mind.drift.reward (G.input t) b-predictionReference E.mind.drift (G.state t) a b :=
      fun i ↦ (vector_reference E.mind (G.input t) (G.pulse t) (G.state t) i a b).1
    by_cases hn : Nonempty (Fin N)
    · exact h (Classical.choice hn)
    · simp only [assembledResidual,predictionReference]
      have : IsEmpty (Fin N) := not_nonempty_iff.mp hn
      simp
  · intro i b a u'
    rw [← he]
    exact Transactions.delivery_contribution_own E ω t u' i b a

end
end MindFormal.Prospect
