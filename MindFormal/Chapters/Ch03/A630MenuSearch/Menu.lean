import MindFormal.Run.A630MenuSearch.MenuAdapter
import MindTag
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {T : A595Finite.Template E a H} {M : ℕ}

/-- SF1.15--16's common F1 event carries the declared inspection read,
all native winning answers and the empty-menu deferral. Full stream,
writer, release, guard and rival margins are those of the merged template. -/
@[clause "03.21" 26]
theorem result_03_21_26_menu_L634 [Finite J] (D : MenuAdapter T M) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧ D.menu.Success ω ∧ D.Agreement ω :=
  D.event

end
end MindFormal.A630MenuSearch
