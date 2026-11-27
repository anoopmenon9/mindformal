import MindFormal.Example.A617Choice.TrainingCoefficients
import MindFormal.Tools.A617Choice.TrainingBlock
import MindFormal.Tools.A617Choice.TrainingDrift

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

def block (U : ℝ) : Training.Block :=
  ⟨P.base.β, P.base.m, (mind P).η, 1, P.base.rate, P.ε₀, U⟩

theorem native_relation_writer (s : State d) (u q : Fin (d + 3) → ℝ)
    (i j : Fin (d + 3)) :
    assembledDrift (driftData P) u q s (.inl (i, j)) =
      gain P.base.m P.εM (fun t b ↦ |assembledResidual (driftData P) u s t b|) / P.base.m *
        relationWriter P.base.β P.base.m
          (fun k ↦ drive P.ε₀ P.L P.εF (u k) (q k) (mindValue s k))
          (mindActivity s) (fun k ↦ mindTrace s k ()) (mindRelation s) i j := by
  rw [relationWriter_expanded]
  simp only [assembledDrift, driftData, canonicalPresenceData, EquationInstance.drift, mind,
    Sum.elim, PageFamily.presence, Bool.false_eq_true, ite_false]
  field_simp [P.base.m_pos.ne']

theorem native_value_writer (s : State d) (hs : PhysicalMindState s)
    (u q : Fin (d + 3) → ℝ) (i : Fin (d + 3)) (b : Fin 2) :
    assembledDrift (driftData P) u q s (.inr (.inr (.inl (i, b, ())))) =
      valueWriter ((mind P).η b) P.base.rate 1
        (fun k ↦ u (primaryPort d k) / P.dp) (mindActivity s)
        (fun k ↦ mindTrace s k ()) (fun k b ↦ mindValue s k b ()) i b := by
  change mindTrace s i () * (mind P).η b * assembledResidual (driftData P) u s () b = _
  rw [residual_eq P s hs]
  simp only [valueWriter, valueCoefficient, div_one, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

theorem native_gain_ratio (s : State d) (u : Fin (d + 3) → ℝ) :
    1 ≤ gain P.base.m P.εM (fun t b ↦ |assembledResidual (driftData P) u s t b|) / P.base.m ∧
      gain P.base.m P.εM (fun t b ↦ |assembledResidual (driftData P) u s t b|) / P.base.m ≤
        1 + P.εM := by
  have hh := gain_bounds P.base.m_pos P.εM_pos.le
    (fun t b ↦ |assembledResidual (driftData P) u s t b|) (fun _ _ ↦ abs_nonneg _)
  constructor
  · exact (le_div_iff₀ P.base.m_pos).2 (by simpa using hh.1)
  · exact (div_le_iff₀ P.base.m_pos).2 (by nlinarith [hh.2])

end
end MindFormal.A617Choice.TrainingFamily
