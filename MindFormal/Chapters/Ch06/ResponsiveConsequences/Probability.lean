import MindFormal.Chapters.Ch11.ReachablePassage.Event
import MindFormal.Chapters.Ch06.ResponsiveConsequences.Continuation
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
open Page

/-- SR9--SR12: primitive attainable-mode coefficient tests and the complete
integrated input/focus drift discrepancy produce a common full-state event
and both finite-deadline passage inclusions on the original own-noise run.
The discrepancy includes every relation, value and trace coordinate. -/
theorem finite_probability (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (hH : H ≤ E.horizon) (R : LearningReference E.mind.drift H)
    (B : Set (MindState (Fin N) n T Λ))
    (modes : Ω → ℝ → Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (L δ b A r : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hb : 0 < b) (hA : 0 ≤ A)
    (hroom : completeError H L δ b A < r)
    (hbox : ∀ t, ∀ s, PhysicalMindState s → ‖s-R.path t‖ ≤ r → s ∈ B)
    (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (stream : Set Ω) (εstream εinit : ℝ)
    (hstreamMass : E.ground.μ.real streamᶜ ≤ εstream)
    (hinitMass : E.ground.μ.real {ω | δ < ‖(E.start.state ω).val-R.start.val‖} ≤ εinit)
    (attained : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H,
      ((E.supportHistory ω).input t,(E.supportHistory ω).pulse t) ∈ modes ω t)
    (lip : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s ∈ B, PhysicalMindState s → ∀ z ∈ B, PhysicalMindState z →
      ‖assembledDrift E.mind.drift uq.1 uq.2 s-
        assembledDrift E.mind.drift uq.1 uq.2 z‖ ≤ L*‖s-z‖)
    (loading : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s ∈ B, PhysicalMindState s → ∀ c,
      (∃ i l, c = .inr (.inr (.inr (i,l)))) ∨
        ∑ j, (E.mind.amplitude (s,uq.1,uq.2) c j)^2 ≤ Gd c^2)
    (budget : ∀ ω ∈ stream, (∫⁻ t in Ioc (0 : ℝ) H, ⨆ s : B,
      ENNReal.ofReal ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s.val-
        assembledDrift E.mind.drift (R.input t) (R.mode t) s.val‖) ≤ ENNReal.ofReal A)
    (i : Fin N) (α : ℝ) :
    let err := completeError H L δ b A
    let price := completeFailure H b Gd+εstream+εinit
    let hit := {ω | ∃ t ∈ Icc (0 : ℝ) H, α ≤ (E.supportHistory ω).state t (.inr (.inl i))}
    (∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-price ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) H,
          ‖(E.supportHistory ω).state t-R.path.IccExtend H.property t‖ ≤ err ∧
          ‖(E.supportHistory ω).state t-R.path.IccExtend H.property t‖ < r ∧
          (E.supportHistory ω).state t ∈ B) ∧
    ((∀ t ∈ Icc (0 : ℝ) H,
      R.path.IccExtend H.property t (.inr (.inl i))+err < α) →
      E.ground.μ.real hit ≤ min 1 price) ∧
    ((∃ t ∈ Icc (0 : ℝ) H,
      α+err ≤ R.path.IccExtend H.property t (.inr (.inl i))) →
      max 0 (1-price) ≤ E.ground.μ.real hit) := by
  classical
  intro err price hit
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨good,hm,hs,hp,hg⟩ := Page.reachable_complete_event E H hH R B modes
    L δ b A r hL hδ hb hA hroom hbox Gd stream εstream εinit
    hstreamMass hinitMass attained lip loading budget
  have mass : 1-price ≤ E.ground.μ.real good := by dsimp [price]; linarith
  have coord (ω) (hω : ω ∈ good) (t) (ht : t ∈ Icc (0 : ℝ) H) :
      |(E.supportHistory ω).state t (.inr (.inl i))-
        R.path.IccExtend H.property t (.inr (.inl i))| ≤ err := by
    exact (norm_le_pi_norm ((E.supportHistory ω).state t-
      R.path.IccExtend H.property t) (.inr (.inl i))).trans ((hg ω hω).2 t ht).1
  refine ⟨⟨good,hm,hs,mass,hg⟩,?_,?_⟩
  · intro miss
    have incl : hit ⊆ goodᶜ := by
      rintro ω ⟨t,ht,ha⟩ hω
      have hc := (abs_le.mp (coord ω hω t ht)).2
      linarith [miss t ht]
    have comp := probReal_add_probReal_compl (μ := E.ground.μ) hm
    exact le_min (measureReal_le_one) ((measureReal_mono incl).trans (by linarith))
  · rintro ⟨t,ht,ha⟩
    have incl : good ⊆ hit := by
      intro ω hω
      refine ⟨t,ht,?_⟩
      have hc := (abs_le.mp (coord ω hω t ht)).1
      linarith
    exact max_le measureReal_nonneg (mass.trans (measureReal_mono incl))

end
end MindFormal.ResponsiveConsequences
