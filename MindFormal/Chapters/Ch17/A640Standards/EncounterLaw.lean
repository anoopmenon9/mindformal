import MindTag
import MindFormal.Run.A640Standards.Encounter

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld NativeRows MinorizedInvariant KernelPoisson
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X))

def encounterFreeRow : X → ℝ := row (p.kernel E) p.actRead Prod.fst

def encounterQueryRow (D : ((a : A) → Option (Fin (N a))) → Prop) : X → ℝ :=
  row (p.kernel E) p.actRead (fun r ↦ r.1 && decide (D r.2.1))

/-- UO1.5 for every joint act query, including missing-act queries. The
whole record kernel and both rows have been constructed from the original
native experiment. For an invariant reached retained law this is its
settled encounter read; existence and convergence are separate conclusions
below. The identity in fact holds for every entering probability law. -/
@[clause "19.22" 14]
theorem result_19_22_14_L641 (π : Measure X) [IsProbabilityMeasure π]
    (D : ((a : A) → Option (Fin (N a))) → Prop) :
    (p.marks E π).price Prod.fst (fun r ↦ decide (D r.2.1)) true =
      (∫ x, encounterQueryRow E p D x ∂π) / (∫ x, encounterFreeRow E p x ∂π) := by
  simpa [EncounterProtocol.marks,encounterFreeRow,encounterQueryRow,freeRatio] using
    NativeRows.price_ratio (p.kernel E) π p.actRead p.actRead_measurable Prod.fst
      (fun r ↦ decide (D r.2.1)) true

/-- UO1.6 on two complete native continuations and their actual retained
marginals. The centered Poisson series is constructed from positive block
minorization. It retains the changed current query, changed free sampling
and changed future encounters. Neither a stationary law nor minorization
for the second continuation is manufactured from quietness. -/
@[clause "19.22" 15]
theorem result_19_22_15_L641
    (E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (p' : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X))
    (D : ((a : A) → Option (Fin (N a))) → Prop)
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positiveε : ε ≠ 0) (m : ℕ) (hm : 0 < m)
    (minor : ∀ x, ε • ν ≤ power (p.transition E) m x)
    (π π' : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (invariant : p.transition E ∘ₘ π = π) (invariant' : p'.transition E' ∘ₘ π' = π')
    (positive : 0 < ∫ x, encounterFreeRow E p x ∂π)
    (positive' : 0 < ∫ x, encounterFreeRow E' p' x ∂π') :
    let G := encounterQueryRow E p D
    let G' := encounterQueryRow E' p' D
    let w := encounterFreeRow E p
    let w' := encounterFreeRow E' p'
    let q := freeRatio π G w
    let h := solution (p.transition E) (fun x ↦ G x-q*w x)
    freeRatio π' G' w'-q =
      (∫ x, (G' x-G x)-q*(w' x-w x)+
        ((∫ y, h y ∂p'.transition E' x)-(∫ y, h y ∂p.transition E x)) ∂π') /
          (∫ x, w' x ∂π') := by
  exact freeRatio_difference (p.transition E) (p'.transition E') ν ε hε positiveε m hm minor
    π π' invariant invariant'
    (row_measurable _ _ p.actRead_measurable _)
    (row_measurable _ _ p'.actRead_measurable _)
    (row_measurable _ _ p.actRead_measurable _)
    (row_measurable _ _ p'.actRead_measurable _)
    (row_bound _ _ _) (row_bound _ _ _) (row_bound _ _ _) (row_bound _ _ _)
    positive positive'

/-- The source's positive block criterion constructs a unique invariant
of the actual complete-record retained kernel and a uniform geometric
convergence rate from every entering preparation. Free reads require a
positive denominator at that constructed invariant, as in UO1.5. -/
@[clause "19.22" 29]
theorem result_19_22_29_L641
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positiveε : ε ≠ 0) (m : ℕ) (hm : 0 < m)
    (minor : ∀ x, ε • ν ≤ power (p.transition E) m x) :
    ∃ π : Measure X, IsProbabilityMeasure π ∧ p.transition E ∘ₘ π = π ∧
      (∀ (ζ : Measure X) [IsProbabilityMeasure ζ],
        p.transition E ∘ₘ ζ = ζ → ζ=π) ∧
      (∀ (ζ : Measure X) [IsProbabilityMeasure ζ] (k : ℕ) (s : Set X),
        |(iterate (p.transition E) ζ k s).toReal-(π s).toReal| ≤
          (1-ε).toReal^(k/m)) ∧
      Filter.Tendsto (fun k : ℕ ↦ (1-ε).toReal^(k/m)) Filter.atTop (nhds 0) ∧
      (0 < ∫ x, encounterFreeRow E p x ∂π →
        ∀ (ζ : Measure X) [IsProbabilityMeasure ζ]
          (D : ((a : A) → Option (Fin (N a))) → Prop),
        Filter.Tendsto
          (fun k ↦ freeRatio (iterate (p.transition E) ζ k)
            (encounterQueryRow E p D) (encounterFreeRow E p)) Filter.atTop
          (nhds (freeRatio π (encounterQueryRow E p D) (encounterFreeRow E p)))) := by
  obtain ⟨π,hπ,hi,hb⟩ := exists_invariant_blocks (p.transition E) ν ε hε m positiveε minor
  let : IsProbabilityMeasure π := hπ
  have hr := rate_tendsto ε hε positiveε hm
  refine ⟨π,hπ,hi,fun ζ _ hz ↦ invariant_unique_blocks (p.transition E) ν ε hε
    m positiveε minor ζ π hz hi,hb,hr,?_⟩
  intro hf ζ _ D
  have reads (g : X → ℝ) (hg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ 1) :
      Filter.Tendsto (fun k ↦ ∫ x, g x ∂iterate (p.transition E) ζ k)
        Filter.atTop (nhds (∫ x, g x ∂π)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hz := squeeze_zero (fun k ↦ norm_nonneg
        ((∫ x, g x ∂iterate (p.transition E) ζ k)-(∫ x, g x ∂π)))
      (fun k ↦ iterate_integral_bound_blocks (p.transition E) ν ε hε m minor π hi ζ k hg bg)
      (by simpa using hr.const_mul 2)
    simpa only [Real.dist_eq,Real.norm_eq_abs,one_mul] using hz
  exact (reads _ (row_measurable _ _ p.actRead_measurable _) (row_bound _ _ _)).div
    (reads _ (row_measurable _ _ p.actRead_measurable _) (row_bound _ _ _)) hf.ne'

end
end MindFormal.A640Standards
