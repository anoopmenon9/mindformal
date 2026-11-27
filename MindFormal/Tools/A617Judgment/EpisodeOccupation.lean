import MindFormal.Tools.A617Judgment.EpisodeMaximal
set_option linter.style.header false

/-! A source-computed centered Poisson solution supplies one measurable
finite-horizon occupation event. Its failure bill has the printed NC1
constant; neither the event nor the enclosure is a hypothesis. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology NNReal ENNReal BigOperators
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [TopologicalSpace I] [DiscreteTopology I]

namespace Clock.Corrector

def safe (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    (z : ℝ) : Set (Space (I → I)) := {ω | Simple ω ∧ c.maximal q ρ ω ≤ ENNReal.ofReal z}

omit [DecidableEq I] in
theorem safe_measurable (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] (z : ℝ) : MeasurableSet (c.safe q ρ z) :=
  measurableSet_simple.inter (measurableSet_le (c.maximal_measurable q ρ) measurable_const)

omit [DecidableEq I] in
theorem safe_compl_le (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] {z : ℝ} (hz : 0 < z) :
    (law q ρ).real (c.safe q ρ z)ᶜ ≤ 16*(q : ℝ)*(c.p.bound c.A)^2*c.H/z^2 := by
  have he : (c.safe q ρ z)ᶜ =ᵐ[law q ρ] {ω | ENNReal.ofReal z < c.maximal q ρ ω} := by
    filter_upwards [simple_ae q ρ] with ω hω
    simp [safe,hω,not_le]
  rw [measureReal_congr he]
  exact c.maximal_tail q ρ hz

omit [DecidableEq I] in
theorem safe_probability (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] {z : ℝ} (hz : 0 < z) :
    1-min 1 (16*(q : ℝ)*(c.p.bound c.A)^2*c.H/z^2) ≤ (law q ρ).real (c.safe q ρ z) := by
  have hh := c.safe_compl_le q ρ hz
  rw [probReal_compl_eq_one_sub (c.safe_measurable q ρ z)] at hh
  by_cases hb : 16*(q : ℝ)*(c.p.bound c.A)^2*c.H/z^2 ≤ 1
  · rw [min_eq_right hb]
    linarith
  · rw [min_eq_left (not_le.mp hb).le,sub_self]
    exact measureReal_nonneg

omit [DecidableEq I] [MeasurableSingletonClass I] [TopologicalSpace I] [DiscreteTopology I] in
theorem safe_bound (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] {z : ℝ} (hz : 0 ≤ z)
    {ω : Space (I → I)} (hω : ω ∈ c.safe q ρ z) {t : ℝ} (ht : t ≤ c.H) :
    |c.actual q ρ t ω| ≤ z := by
  apply (ENNReal.ofReal_le_ofReal_iff hz).mp
  rw [← Real.enorm_eq_ofReal_abs]
  exact (le_iSup₂ (f := fun t (_ : t ≤ c.H) ↦ ‖c.actual q ρ t ω‖ₑ) t ht).trans hω.2

end Clock.Corrector

namespace Quadratic
variable [Nonempty I]

def corrector (G : Generator I) (d : I → ℝ) (h : Quadratic I)
    {ν rate A H : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 ≤ A)
    (hH : 0 < H) (K : ℕ) (hK : H < K) (initial : I) : Clock.Corrector I where
  p := normalizedSolution G d ν rate A h
  ν := ν
  rate := rate
  A := A
  ν_pos := hν
  rate_pos := hrate
  A_nonneg := hA
  K := K
  H := H
  H_pos := hH
  H_lt_K := hK
  initial := initial

/-- The actual chronological episode world enjoys the source occupation
bound at every time in the certified horizon on one constructed event. -/
theorem occupation_event (G : Generator I) (hir : G.Irreducible) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) (h : Quadratic I)
    {ν rate A H z : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 ≤ A)
    (hH : 0 < H) (K : ℕ) (hK : H < K) (initial : I)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i) (hz : 0 < z) :
    ∃ E : Set (Clock.Space (I → I)), MeasurableSet E ∧
      1-min 1 (16*(q : ℝ)*(bound (normalizedSolution G d ν rate A h) A)^2*H/z^2) ≤
        (Clock.law q (G.markLaw q hq hcap)).real E ∧
      ∀ ω ∈ E, Clock.Simple ω ∧ ∀ t ∈ Icc 0 H,
        |∫ s in 0..t, path h ν rate A (Clock.world ω K initial)
          (Clock.world ω K initial s) s-average G d ν rate A h| ≤
            2*bound (normalizedSolution G d ν rate A h) A+z := by
  let c := corrector G d h hν hrate hA hH K hK initial
  let ρ := G.markLaw q hq hcap
  refine ⟨c.safe q ρ z,c.safe_measurable q ρ z,c.safe_probability q ρ hz,?_⟩
  intro ω hω
  refine ⟨hω.1,?_⟩
  intro t ht
  have hm (i : I) : MeasurableSet {s | Clock.world ω K initial s = i} :=
    (Clock.world_measurable ω K initial) (measurableSet_singleton i)
  have hb := occupation_bound G hir d hd hds hν hrate hA ht.1 h
    (Clock.world ω K initial) hm initial
  have he := c.actual_eq_dynkin G q hq hcap ω hω.1 ht.1 ht.2
  have hs := c.safe_bound q ρ hz.le hω ht.2
  change |c.actual q ρ t ω| ≤ z at hs
  rw [he] at hs
  exact hb.trans (add_le_add le_rfl hs)

end Quadratic
end
end MindFormal.A617Judgment.Episodes
