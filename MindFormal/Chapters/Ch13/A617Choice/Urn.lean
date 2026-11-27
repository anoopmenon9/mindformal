import MindFormal.Example.A617Choice.Catalogue
import MindFormal.Example.A617Choice.Continuing
import MindFormal.Chapters.Ch13.A617Choice.Prospect
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open Set MeasureTheory ProbabilityTheory DescriptionFamily
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A received preparation with no played-urn outcome stream: its world
has only fixed baseline deliveries and strict-past sensory act returns.
For each fixed history it reads no random environmental mark. Either
of the two compared labels can be its actual first act, before a return
or any played-urn delivery. The freely specified initial activation is
an allowed description representation, not a learned urn frequency. -/
theorem urn_free_native_preparation {e s : ℝ} (he : 0 < e) (hs : 0 < s)
    (k : Fin 2) (G : EquationGround Ω (Coord 3)) (hG : CompletedEquationGround G) :
    let P := parameters 3 (by omega) he hs
    let port : Fin 3 := k.castLE (by omega)
    let X := catalogueStart port
    let u : Fin 3 → ℝ := fun _ ↦ 1
    let hu : 0 ≤ u := fun _ ↦ by norm_num
    let E := experiment P false false X u hu G hG
    Continuing P false false X u hu G hG port port ∧
    (∀ t h ω, (world P false false u hu G).world t h ω = returnRead e u h) ∧
    (∀ i j, mindRelation X.val i j = 0) ∧ (∀ i b, mindValue X.val i b () = 0) ∧
    ∀ H : ℝ≥0, G.μ.real {ω |
      (((E.supportHistory ω).native H false).search 0).event = some (0, port)} = 1 := by
  dsimp only
  let P := parameters 3 (by omega) he hs
  let port : Fin 3 := k.castLE (by omega)
  let u : Fin 3 → ℝ := fun _ ↦ 1
  let hu : 0 ≤ u := fun _ ↦ by norm_num
  have hw := catalogue_start_winner (by omega : 2 ≤ 3) port he hs false false
  refine ⟨continuing P false false (catalogueStart port) u hu G hG port port
    (hw true) (hw false), fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  intro H
  let := G.probability
  have hevent : {ω |
      ((((experiment P false false (catalogueStart port) u hu G hG).supportHistory ω).native
        H false).search 0).event = some (0, port)} = univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact own_initial_event P false false (catalogueStart port) u hu G hG
      false port (hw false) ω H
  rw [hevent, probReal_univ]

/-- 16.12.20: no implication from zero encounters with the particular
urn to ambiguity aversion. Label zero may denote the ambiguous bet or
the known bet: the received world has no urn-outcome sampling, and the
allowed described activation can favor either label with an actual
native act of probability one. Initial relations and values are zero;
positive baseline primary inputs, both unequal writers, nonconstant gain,
focus, positive original noise, all rivals and causal returns continue.
Thus an adverse-format representation or bank is an additional condition,
as in the separately proved matched-target Ellsberg sufficient test. -/
@[clause "16.12" 20]
theorem result_16_12_20_L621 : Proven (@urn_free_native_preparation) :=
  @urn_free_native_preparation

end
end MindFormal.A617Choice
