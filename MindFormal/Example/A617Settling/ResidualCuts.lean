import MindFormal.Example.A617Settling.ResidualInformation
import MindFormal.Run.A617Settling.ResidualCuts
import MindFormal.Tools.A617Settling.ConeDrift
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Actual residual IV/V slots are original stopping times, including
arbitrary finite entering clocks. A common full-measure set supplies the
noise cones at every slot censored at every integer deadline. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def nativeCut (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (c : A × Bool) (H : ℝ≥0) (j : ℕ) (ω : Ω) : ℝ≥0 :=
  historyCut ((residualSegment ε hε G complete H s (residualSources G ω)).history c).val j H

theorem nativeCut_stopping (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (c : A × Bool) (H : ℝ≥0) (j : ℕ) :
    IsStoppingTime G.filtration (fun ω ↦ (nativeCut ε hε G complete s c H j ω : WithTop ℝ≥0)) := by
  unfold nativeCut
  apply historyCut_stopping G.filtration
    (fun K ω ↦ ((residualSegment ε hε G complete K s (residualSources G ω)).history c).val)
  · intro K
    exact measurable_subtype_coe.comp ((measurable_pi_apply c).comp
      (residual_history_adapted ε hε G complete s K))
  · intro S K hSK ω
    exact residual_history_closed_censor ε hε G complete S K hSK s (residualSources G ω) c

theorem nativeCut_at_hit (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (c : A × Bool) (H : ℝ≥0) (j : ℕ) (ω : Ω)
    (t : ℝ≥0) (i : Fin 1)
    (he : (((residualSegment ε hε G complete H s (residualSources G ω)).observe
      (residualSegment ε hε G complete H s (residualSources G ω)).path c).search j).event =
        some ((t : ℝ), i)) : nativeCut ε hε G complete s c H j ω = t := by
  let D := residualSegment ε hε G complete H s (residualSources G ω)
  change ((D.observe D.path c).search j).event = some ((t : ℝ),i) at he
  have ht : t ≤ H := ((D.observe D.path c).search j).attained _ _ he |>.2.1
  unfold nativeCut historyCut
  rw [(residual_group_full_solution D).2 c]
  simp only [nativeActionHistory,he,SlotFull,Real.toNNReal_coe,min_eq_left ht]
  exact ite_eq_left (by intro h; cases h)

theorem nativeCut_cones (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    ∀ᵐ ω ∂G.μ, ∀ (c : A × Bool) (H j : ℕ), ∀ K : ℝ, ∀ δ : ℝ≥0, 0 < δ →
      ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧
        K*(t : ℝ) < ε *
          (G.brownian (c.1,.inr (.inl 0)) (nativeCut ε hε G complete s c H j ω+t) ω-
            G.brownian (c.1,.inr (.inl 0)) (nativeCut ε hε G complete s c H j ω) ω-
            (1/10 : ℝ)*
              (|G.brownian (c.1,.inr (.inr (.inl (0,0,()))))
                (nativeCut ε hε G complete s c H j ω+t) ω-
                G.brownian (c.1,.inr (.inr (.inl (0,0,()))))
                  (nativeCut ε hε G complete s c H j ω) ω|+
               |G.brownian (c.1,.inr (.inr (.inl (0,1,()))))
                (nativeCut ε hε G complete s c H j ω+t) ω-
                G.brownian (c.1,.inr (.inr (.inl (0,1,()))))
                  (nativeCut ε hε G complete s c H j ω) ω|)) := by
  let : IsProbabilityMeasure G.μ := G.probability
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian,G.adapted,G.joint_independent,G.future_independent⟩
  apply ae_all_iff.mpr
  intro c
  apply ae_all_iff.mpr
  intro H
  apply ae_all_iff.mpr
  intro j
  have hxv : ((c.1,.inr (.inl 0)) : A × UnconfinedLearning.Coord) ≠
      (c.1,.inr (.inr (.inl (0,0,())))) := by simp
  have hxw : ((c.1,.inr (.inl 0)) : A × UnconfinedLearning.Coord) ≠
      (c.1,.inr (.inr (.inl (0,1,())))) := by simp
  filter_upwards [stopping_cone_dominates hB _ _ _ hxv hxw
    (nativeCut_stopping ε hε G complete s c H j)] with ω hω K δ hδ
  simpa only [BrownianFiltration.futureAt,BrownianFiltration.future] using hω ε hε K δ hδ

end
end MindFormal.A617Settling.Residual
