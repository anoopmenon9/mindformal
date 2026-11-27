import MindFormal.Run.SupportHistory

set_option linter.style.header false

namespace MindFormal.A652Semantic
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem history_data (E : StateExperiment Ω N n T Λ J) (ω : Ω) :
    (E.supportHistory ω).data=canonicalPresenceData E.mind.drift := rfl

theorem history_start (E : StateExperiment Ω N n T Λ J) (ω : Ω) :
    (E.supportHistory ω).start=E.start.state ω := rfl

end
end MindFormal.A652Semantic
