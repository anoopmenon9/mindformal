import MindFormal.Chapters.Ch11.A617PaperConsumers.Routes

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Logic
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 25.2.12. P: an arbitrary admitted ordered telling, with existing
consequence, antecedent and if contents, all actual values, predictions,
focus, returns and signed initial links. H: for instantaneous positive
writing, the surviving sender presence and CO1.4 bracket are positive at
the zero link; for a finite threshold, CO1.5's signed overlap bill must
dominate its actual integrating-factor threshold. C: both forward links
obey these exact criteria on one full-measure event, and both stochastic
overlaps are adapted original-innovation integrals. The two senders need
not be distinct. Overprediction can reverse the write; no unconditional
positive write, transferred new-pair link or acquired response is asserted.
Successful forward recall additionally pays the part-5 route theorem. -/
@[clause "25.2" 12]
theorem result_25_2_12_L622 (E : StateExperiment Ω N n T Λ J)
    (consequence antecedent ifWord : Fin N) :
    (∀ sender ∈ ({antecedent, ifWord} : Finset (Fin N)),
      StronglyAdapted E.ground.filtration (linkInnovation E consequence sender)) ∧
    (∀ ω (t : Icc (0 : ℝ) (E.horizon : ℝ)) sender,
      sender ∈ ({antecedent, ifWord} : Finset (Fin N)) →
      (E.supportHistory ω).W t consequence sender = 0 →
      let G := E.supportHistory ω
      (0 < assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
        (.inl (consequence, sender)) ↔
        0 < G.p t sender ∧ 0 < linkBracket G consequence sender t)) ∧
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon, ∀ w : ℝ,
      ∀ sender ∈ ({antecedent, ifWord} : Finset (Fin N)),
        let G := E.supportHistory ω
        (w ≤ G.W t consequence sender ↔ linkFactor G consequence sender t * w ≤
          G.W 0 consequence sender +
            (∫ s in (0 : ℝ)..(t : ℝ), linkFactor G consequence sender s *
              nativeWriterForcing G consequence sender s) +
            linkInnovation E consequence sender t ω) := by
  refine ⟨fun sender _ ↦ link_innovation_adapted E consequence sender, ?_, ?_⟩
  · intro ω t sender _ hz
    exact (result_25_2_3_L622 E ω t consequence sender hz).1
  · filter_upwards [(result_25_2_4_L622 E consequence antecedent).2,
      (result_25_2_4_L622 E consequence ifWord).2] with ω ha hi t ht w sender hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact (ha t ht w).1
    · exact (hi t ht w).1

end
end MindFormal.A617PaperConsumers
