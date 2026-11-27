import MindFormal.Tools.A617Judgment.EpisodeOccupation
import MindFormal.Tools.A617Judgment.EpisodeMoments
set_option linter.style.header false

/-! One event for the complete finite occupation family. Every failure is
charged once by a union bound; the histories share the same episode clock. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology NNReal ENNReal BigOperators
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [TopologicalSpace I] [DiscreteTopology I]

namespace Clock.Corrector
variable {J : Type*} [Fintype J]

omit [DecidableEq I] in
theorem finite_safe_probability (c : J → Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] (z : J → ℝ) (hz : ∀ j, 0 < z j) :
    1-min 1 (∑ j,16*(q : ℝ)*((c j).p.bound (c j).A)^2*(c j).H/(z j)^2) ≤
      (law q ρ).real (⋂ j, (c j).safe q ρ (z j)) := by
  have hm : MeasurableSet (⋂ j, (c j).safe q ρ (z j)) :=
    MeasurableSet.iInter fun j ↦ (c j).safe_measurable q ρ (z j)
  have hb : (law q ρ).real (⋂ j, (c j).safe q ρ (z j))ᶜ ≤
      ∑ j,16*(q : ℝ)*((c j).p.bound (c j).A)^2*(c j).H/(z j)^2 := by
    rw [compl_iInter]
    exact (measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum fun j _ ↦ (c j).safe_compl_le q ρ (hz j))
  rw [probReal_compl_eq_one_sub hm] at hb
  by_cases hh : (∑ j,16*(q : ℝ)*((c j).p.bound (c j).A)^2*(c j).H/(z j)^2) ≤ 1
  · rw [min_eq_right hh]
    linarith
  · rw [min_eq_left (not_le.mp hh).le,sub_self]
    exact measureReal_nonneg

end Clock.Corrector

namespace Quadratic
variable [Nonempty I]

theorem finite_occupation_event {J : Type*} [Fintype J] [Nonempty J]
    (G : Generator I) (hir : G.Irreducible) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) (h : J → Quadratic I)
    {ν rate A H : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 ≤ A)
    (hH : 0 < H) (K : ℕ) (hK : H < K) (initial : I)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i)
    (z : J → ℝ) (hz : ∀ j, 0 < z j) :
    ∃ E : Set (Clock.Space (I → I)), MeasurableSet E ∧
      1-min 1 (∑ j,16*(q : ℝ)*(bound (normalizedSolution G d ν rate A (h j)) A)^2*H/(z j)^2) ≤
        (Clock.law q (G.markLaw q hq hcap)).real E ∧
      ∀ ω ∈ E, Clock.Simple ω ∧ ∀ j t, t ∈ Icc 0 H →
        |∫ s in 0..t, path (h j) ν rate A (Clock.world ω K initial)
          (Clock.world ω K initial s) s-average G d ν rate A (h j)| ≤
            2*bound (normalizedSolution G d ν rate A (h j)) A+z j := by
  let c (j : J) := corrector G d (h j) hν hrate hA hH K hK initial
  let ρ := G.markLaw q hq hcap
  let E := ⋂ j, (c j).safe q ρ (z j)
  refine ⟨E,MeasurableSet.iInter (fun j ↦ (c j).safe_measurable q ρ (z j)),
    Clock.Corrector.finite_safe_probability c q ρ z hz,?_⟩
  intro ω hω
  have hs (j : J) : ω ∈ (c j).safe q ρ (z j) := mem_iInter.mp hω j
  have hsimple := (hs (Classical.arbitrary J)).1
  refine ⟨hsimple,?_⟩
  intro j t ht
  have hm (i : I) : MeasurableSet {s | Clock.world ω K initial s = i} :=
    (Clock.world_measurable ω K initial) (measurableSet_singleton i)
  have hb := occupation_bound G hir d hd hds hν hrate hA ht.1 (h j)
    (Clock.world ω K initial) hm initial
  have he := (c j).actual_eq_dynkin G q hq hcap ω hsimple ht.1 ht.2
  have hsafe := (c j).safe_bound q ρ (hz j).le (hs j) ht.2
  change |(c j).actual q ρ t ω| ≤ z j at hsafe
  rw [he] at hsafe
  exact hb.trans (add_le_add le_rfl hsafe)

end Quadratic

/-- The exact N+2N² native baseline family in (N3). -/
abbrev Forcing (I : Type*) := I ⊕ ((I × I) ⊕ (I × I))

omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [TopologicalSpace I] [DiscreteTopology I] in
theorem forcing_card : Fintype.card (Forcing I) = Fintype.card I+2*(Fintype.card I)^2 := by
  simp [Forcing,Fintype.card_sum,Fintype.card_prod]
  ring

def forcing : Forcing I → Quadratic I
  | .inl i => Quadratic.xPolynomial i 1
  | .inr (.inl (j,l)) => Quadratic.rxPolynomial j l 1
  | .inr (.inr (j,i)) => Quadratic.rPolynomial j (Pi.single i 1)

omit [MeasurableSpace I] [MeasurableSingletonClass I] [TopologicalSpace I] [DiscreteTopology I] in
theorem forcing_averages (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate) :
    (∀ i, Quadratic.average G d ν rate A (forcing (.inl i)) = A*d i) ∧
    (∀ j l, Quadratic.average G d ν rate A (forcing (.inr (.inl (j,l)))) =
      traceMoment G d ν rate A j l) ∧
    (∀ j i, Quadratic.average G d ν rate A (forcing (.inr (.inr (j,i)))) =
      crossMoment G d ν rate A j i) :=
  ⟨Quadratic.average_x_one G d hν,
    Quadratic.average_rx G d hd hν hrate,
    Quadratic.average_r_indicator_cross G d hν hrate⟩

end
end MindFormal.A617Judgment.Episodes
