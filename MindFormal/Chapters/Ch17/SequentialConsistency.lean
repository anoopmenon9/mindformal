import MindFormal.Chapters.Ch17.PolicyTests
set_option linter.style.header false

namespace MindFormal.PolicyTests
noncomputable section
open Set Filter Metric
open scoped Topology

/-- The graph uses one completely mixed profile and all its Bayes conditionals.
Taking its closure makes all information sets share one approximating sequence. -/
def consistency {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (mixed : Set X) (bayes : X → Y) : Set (X × Y) :=
  closure {a | a.1 ∈ mixed ∧ a.2 = bayes a.1}

theorem consistency_sequence {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (mixed : Set X) (bayes : X → Y) (b : X) (m : Y) :
    (b, m) ∈ consistency mixed bayes ↔
      ∃ sequence : ℕ → X, (∀ r, sequence r ∈ mixed) ∧
        Tendsto sequence atTop (𝓝 b) ∧ Tendsto (bayes ∘ sequence) atTop (𝓝 m) := by
  rw [consistency, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨a, ha, ht⟩
    refine ⟨fun r ↦ (a r).1, fun r ↦ (ha r).1,
      (continuous_fst.tendsto (b, m)).comp ht, ?_⟩
    have he : (bayes ∘ fun r ↦ (a r).1) = fun r ↦ (a r).2 := by
      funext r
      exact (ha r).2.symm
    rw [he]
    exact (continuous_snd.tendsto (b, m)).comp ht
  · rintro ⟨a, ha, hb, hm⟩
    exact ⟨fun r ↦ (a r, bayes (a r)), fun r ↦ ⟨ha r, rfl⟩, hb.prodMk_nhds hm⟩

def sequentialTest {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (mixed : Set X) (bayes : X → Y) (gain : D → X × Y → ℝ) (a : X × Y) : Prop :=
  (∀ d, gain d a ≤ 0) ∧ a ∈ consistency mixed bayes

theorem sequential_test {X Y D : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (mixed : Set X) (bayes : X → Y) (gain : D → X × Y → ℝ) (b : X) (m : Y) :
    sequentialTest mixed bayes gain (b, m) ↔
      (∀ d, gain d (b, m) ≤ 0) ∧
      ∃ sequence : ℕ → X, (∀ r, sequence r ∈ mixed) ∧
        Tendsto sequence atTop (𝓝 b) ∧ Tendsto (bayes ∘ sequence) atTop (𝓝 m) := by
  exact and_congr_right fun _ ↦ consistency_sequence mixed bayes b m

def fullRegret {σ D : Type*} [Fintype D] [Nonempty D]
    (gain : D → MvPolynomial σ ℝ) (a : σ → ℝ) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty (fun d ↦ MvPolynomial.eval a (gain d)))

/-- In a fixed finite perfect-recall game the pure continuation gains are
finite polynomials in behavior and assessment coordinates. Their continuity
is proved here; no sequential-rationality or consistency conclusion is assumed. -/
theorem sequential_accumulations {σ D : Type*} [Fintype σ] [Fintype D] [Nonempty D]
    (gain : D → MvPolynomial σ ℝ) (graph : Set (σ → ℝ)) (hg : graph.Nonempty)
    (a : ℕ → (σ → ℝ))
    (hr : Tendsto (fun r ↦ fullRegret gain (a r)) atTop (𝓝 0))
    (hc : Tendsto (fun r ↦ infDist (a r) (closure graph)) atTop (𝓝 0)) :
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ limit : σ → ℝ,
      Tendsto (a ∘ φ) atTop (𝓝 limit) →
        (∀ d, MvPolynomial.eval limit (gain d) ≤ 0) ∧ limit ∈ closure graph := by
  intro φ hφ limit hlim
  have ht := hφ.tendsto_atTop
  constructor
  · intro d
    have he := (MvPolynomial.continuous_eval (p := gain d)).continuousAt.tendsto.comp hlim
    exact le_of_tendsto_of_tendsto he (hr.comp ht)
      (Eventually.of_forall fun r ↦
        (Finset.le_sup' (fun d ↦ MvPolynomial.eval (a (φ r)) (gain d))
          (Finset.mem_univ d)).trans (le_max_right _ _))
  · apply (isClosed_closure.mem_iff_infDist_zero (hg.mono subset_closure)).mpr
    exact tendsto_nhds_unique
      ((continuous_infDist_pt (s := closure graph)).tendsto limit |>.comp hlim) (hc.comp ht)

end
end MindFormal.PolicyTests
