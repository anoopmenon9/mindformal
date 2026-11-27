import MindFormal.Chapters.Ch17.A686SharedComparison.SettledParts

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A686SharedComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory Games FiniteDecision
open scoped BigOperators
local instance (D : NativeSetting) : DecidableEq D.A := Classical.decEq _

/-- An equilibrium interpretation is an additional test on these very
native free acts and reached feedback records. All labels retain the original
menu guard and their own declared payoff/response/belief/obedience tests.
The Nash equivalence explicitly tests product play and all mixed deviations.
No productive label or convergence follows from task-score ordering. -/
def PayoffConclusion {D : NativeSetting} (S : ScoredProtocol D) : Prop :=
  ∀ (C F : Type) [Fintype C] [LinearOrder C] [Nonempty C] [Fintype F] [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (decode : (a : D.A) → Fin (D.N a) → Option C)
    (feedback : D.Record → D.A → F) (hf : Measurable feedback) (null : F),
      let T := S.stage decode feedback hf null
      Probability T.joint ∧
      (∀ i s, Probability (T.channel i s)) ∧
      (∀ i s r, T.marks.price T.instrument.free
        (fun y ↦ (T.instrument.act y, T.instrument.record y i)) (s, r) =
          T.joint s * T.channel i s r) ∧
      (T.NoActZero ↔ ∀ s : D.A → Option C, (∃ i, s i = none) → T.joint s = 0) ∧
      (∀ (d : StageComparison D.A C) (fallback : C) (e : EquilibriumLabel),
        e ∈ declaredLabels T (.original d fallback) ↔
          T.NoActZero ∧ e ∈ stageLabels (T.originalView fallback) d) ∧
      (∀ (fallback : C) (u : D.A → (D.A → C) → ℝ),
        let O := T.originalView fallback
        (StageNash O u ↔ ProductLaw O.joint O.marginal ∧
          ∀ i, BestReply (O.marginal i) (gamePayoff O.marginal u i))) ∧
      (∀ (d : StageComparison D.A C) (fallback : C) (e : EquilibriumLabel),
        e ∈ declaredLabels T (.original d fallback) →
          (∀ s : D.A → Option C, (∃ i, s i = none) → T.joint s = 0) ∧
            ∀ s : D.A → C, (T.originalView fallback).joint s = T.joint (fun i ↦ some (s i)))

theorem payoff_conclusion {D : NativeSetting} (S : ScoredProtocol D) : PayoffConclusion S := by
  intro C F hC horder hnonempty hF hDecF mF msF decode feedback hf null
  let T := S.stage decode feedback hf null
  refine ⟨T.joint_probability, T.channel_probability, T.channel_joint, T.noActZero_iff,
    ?_, ?_, ?_⟩
  · intro d fallback e
    rfl
  · intro fallback u
    rfl
  · intro d fallback e passes
    exact original_label_noAct T d fallback e passes

end
end MindFormal.A686SharedComparison
