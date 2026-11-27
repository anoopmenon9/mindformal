import MindFormal.Run.A695LogicPaper.DrawHistory
import MindFormal.Run.SupportHistory

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open A595Paper

variable {Γ Ω J T Λ : Type*} [MeasurableSpace Ω]
  [Fintype J] [Fintype T] [Fintype Λ] {N n : ℕ}

/-- The actual received paper after a native prefix, with the decoder fixed
before the experiment. It reads actual V labels only. -/
def receivedPaper (E : StateExperiment Ω N n T Λ J) (initial : Tape Γ)
    (decode : Fin N → Command Γ) (ω : Ω) (k : ℕ) : Tape Γ :=
  historyState initial decode
    (nativePrefixHistory ((E.supportHistory ω).native E.horizon false) (k+1))

theorem receivedPaper_next (E : StateExperiment Ω N n T Λ J) (initial : Tape Γ)
    (decode : Fin N → Command Γ) (ω : Ω) (k : ℕ) (a : ℝ) (i : Fin N)
    (hevent : ((((E.supportHistory ω).native E.horizon false).search (k+1)).event)=
      some (a,i)) :
    receivedPaper E initial decode ω (k+1)=
      (receivedPaper E initial decode ω k).apply (decode i) := by
  have hh := native_paper_step ((E.supportHistory ω).native E.horizon false)
    initial decode k a i hevent
  simpa only [receivedPaper,receive,show k+1+1=k+2 by omega] using hh

end
end MindFormal.A695LogicPaper.PrivatePaper
