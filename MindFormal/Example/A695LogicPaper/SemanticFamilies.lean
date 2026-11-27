import MindFormal.Example.A695LogicPaper.StarLive
import MindFormal.Example.A695LogicPaper.PairLive
import MindFormal.Example.A695LogicPaper.CountLive
import MindFormal.Tools.A695LogicPaper.SemanticAnnotations

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators

/-- CM fails and Ref holds for the actual acquired star majority. -/
theorem star_semantic_family {failure : ℝ} (hf : 0 < failure) (hhalf : failure < 1/2) :
    ∃ A : Bank Star.generator Star.occupancy 1 (failure/85),
      ∃ (ε : ℝ) (he : 0 < ε) (he1 : ε < 1),
        ∀ (Ω : Type*) [MeasurableSpace Ω] (B : EquationGround Ω (Coord 4))
          (hB : CompletedEquationGround B)
          (clock : ClockRealization B 1
            (Star.generator.markLaw 1 (by norm_num) Star.rate_cap)),
          let R := fun (w : Word) (i : Port) ↦ (1/2:ℝ) < B.μ.real {ω |
            A.starAlpha 0 ≤ mindActivity
              (((A.starTrial B hB clock ε he he1 0 w).supportHistory ω).state
                (CalendarRead.horizon A.C)) i}
          ¬Semantics.CM R ∧ Semantics.Ref R := by
  obtain ⟨A,ε,he,he1,_,_,h⟩ := acquired_star_family hf
  refine ⟨A,ε,he,he1,?_⟩
  intro Ω _ B hB clock
  obtain ⟨S,hSm,hSp,hS,hm⟩ := h Ω B hB clock 0
  have hrel (w : Word) (i : Port) := hm hhalf w i
  change ∀ (w : Word) (i : Port),_ ↔ star w.list i=true at hrel
  refine ⟨Semantics.star_failure _ hrel,?_⟩
  intro w i hi
  exact (hrel w i).mpr (Semantics.star_ref_table w i hi)

/-- Acquired pairs supply the matching classical semantic control and
the CM-preserving crowded table on their actual majority instruments. -/
theorem pair_semantic_family {failure : ℝ} (hf : 0 < failure) (hhalf : failure < 1/2) :
    ∃ A : Bank Pair.generator Pair.occupancy 100000000 (failure/85),
      ∃ (ε : ℝ) (he : 0 < ε) (he1 : ε < 1),
        ∀ (Ω : Type*) [MeasurableSpace Ω] (B : EquationGround Ω (Coord 4))
          (hB : CompletedEquationGround B)
          (clock : ClockRealization B 100000000
            (Pair.generator.markLaw 100000000 (by norm_num) Pair.rate_cap)) (r : Fin 3),
          let R := fun (w : Word) (i : Port) ↦ (1/2:ℝ) < B.μ.real {ω |
            A.pairAlpha r ≤ mindActivity
              (((A.pairTrial B hB clock ε he he1 r w).supportHistory ω).state
                (CalendarRead.horizon A.C)) i}
          if r=1 then Semantics.CM R
          else Semantics.Ref R ∧ Semantics.CM R ∧ Semantics.Closed R ∧ Semantics.Invariant R := by
  obtain ⟨A,ε,he,he1,_,_,h⟩ := acquired_pair_family hf
  refine ⟨A,ε,he,he1,?_⟩
  intro Ω _ B hB clock r
  obtain ⟨S,hSm,hSp,hS,hm⟩ := h Ω B hB clock r
  split_ifs with hr
  · apply Semantics.crowded_control
    intro w i
    simpa only [pairRelation,ite_eq_left hr] using hm hhalf w i
  · apply Semantics.classical_control
    intro w i
    simpa only [pairRelation,ite_eq_right hr] using hm hhalf w i

/-- The same encoded atomic annotation witnesses failures of Ref,
semantic closure and equivalent descriptions at the count-two majority. -/
theorem count_semantic_family {failure : ℝ} (hf : 0 < failure) (hhalf : failure < 1/2) :
    ∃ A : Bank Star.generator Star.occupancy 1 (failure/85),
      ∃ (ε : ℝ) (he : 0 < ε) (he1 : ε < 1),
        ∀ (Ω : Type*) [MeasurableSpace Ω] (B : EquationGround Ω (Coord 4))
          (hB : CompletedEquationGround B)
          (clock : ClockRealization B 1
            (Star.generator.markLaw 1 (by norm_num) Star.rate_cap)),
          let R := fun (w : Word) (i : Port) ↦ (1/2:ℝ) < B.μ.real {ω |
            A.countAlpha ≤ mindActivity
              (((A.countTrial B hB clock ε he he1 w).supportHistory ω).state
                (CalendarRead.horizon A.C)) i}
          Semantics.CM R ∧ ¬Semantics.Ref R ∧ ¬Semantics.Closed R ∧ ¬Semantics.Invariant R := by
  obtain ⟨A,ε,he,he1,_,_,h⟩ := acquired_count_family hf
  refine ⟨A,ε,he,he1,?_⟩
  intro Ω _ B hB clock
  obtain ⟨S,hSm,hSp,hS,hm⟩ := h Ω B hB clock
  exact ⟨Semantics.count_control _ (hm hhalf),Semantics.count_failures _ (hm hhalf)⟩

end
end MindFormal.A695LogicPaper.Natural
