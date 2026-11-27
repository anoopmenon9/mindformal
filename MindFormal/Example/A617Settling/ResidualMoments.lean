import MindFormal.Example.A617Settling.ResidualTraceMoments
import MindFormal.Example.A617Settling.ResidualRelationAllTime
import MindFormal.Example.A617Settling.ResidualValueAllTime
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The joint all-time moment conclusion on the original finite population.
Every fixed finite residual preparation is allowed, including unfinished
pulses and both release remainders. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_coordinate_uniform_l2 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (j : UnconfinedLearning.Coord) :
    ∃ C : ℝ, ∀ t : ℝ≥0,
      MemLp (fun ω ↦ (native ε hε G complete s a ω).state t j) 2 G.μ ∧
      lpNorm (fun ω ↦ (native ε hε G complete s a ω).state t j) 2 G.μ ≤ C := by
  rcases j with ⟨i,k⟩ | (i | (⟨i,b,u⟩ | ⟨i,u⟩))
  · have hi : i = 0 := Subsingleton.elim _ _
    have hk : k = 0 := Subsingleton.elim _ _
    subst i; subst k
    exact native_relation_uniform_l2 ε hε G complete s a
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact native_activity_uniform_l2 ε hε G complete s a
  · have hi : i = 0 := Subsingleton.elim _ _
    have hu : u = () := Subsingleton.elim _ _
    subst i; subst u
    exact native_value_uniform_l2 ε hε G complete s a b
  · have hi : i = 0 := Subsingleton.elim _ _
    have hu : u = () := Subsingleton.elim _ _
    subst i; subst u
    exact native_trace_uniform_l2 ε hε G complete s a

theorem native_population_uniform_l2 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    ∃ C : ℝ, ∀ (a : A) (j : UnconfinedLearning.Coord) (t : ℝ≥0),
      MemLp (fun ω ↦ (native ε hε G complete s a ω).state t j) 2 G.μ ∧
      lpNorm (fun ω ↦ (native ε hε G complete s a ω).state t j) 2 G.μ ≤ C := by
  choose C hC using native_coordinate_uniform_l2 ε hε G complete s
  refine ⟨∑ a, ∑ j, |C a j|, fun a j t ↦ ⟨(hC a j t).1, ?_⟩⟩
  exact (hC a j t).2.trans ((le_abs_self _).trans
    ((Finset.single_le_sum (fun k _ ↦ abs_nonneg (C a k)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (fun b _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg (C b k)) (Finset.mem_univ a))))

end
end MindFormal.A617Settling.Residual
