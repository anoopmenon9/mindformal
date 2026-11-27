import MindFormal.Chapters.Ch13.ChanceControls.Reference
import MindFormal.Chapters.Ch14.ChanceRoutes
import MindFormal.Tools.ChanceControls.Arithmetic
set_option linter.style.header false

namespace MindFormal.ChanceControls
noncomputable section

/-- The native construction uses exactly the historical PC1.4 expression,
including the zero and square-root branches, in the lower pure layer. -/
theorem contrast_eq_historical (z : Fin 2) (q : Fin 3) :
    Arithmetic.contrast z q = ChanceCycle.controlContrast (Arithmetic.coupling z) q := rfl

/-- The response targets have the same complete pools and positive-part branches. -/
theorem target_eq_historical (z : Fin 2) (q : Fin 3) (i : Fin 2) :
    Arithmetic.target z q i = ChanceCycle.queryTargets (1 / 5) (1 / 100)
      (Arithmetic.coupling z) (1 / 10) (Arithmetic.total z) (Arithmetic.contrast z) q i := rfl

end
end MindFormal.ChanceControls
