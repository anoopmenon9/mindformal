import MindFormal.Chapters.Ch19.Aware
set_option linter.style.header false

namespace MindFormal.Awareness
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} {J : Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)] [Fintype J]

omit [Nonempty A] in
/-- AS1.10 on a common probability space, with each mind's actual own
state-dependent rows. The named target-convolution envelopes keep the full
history and charge their common failure once. Global row bounds are this
corner's loading hypothesis; a stopped-row/local-enclosure replacement is
not silently inferred. No independence between minds or coordinates is used. -/
theorem group_enclosure_own_floor_global_bound_corner
    (E : (a : A) → StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameGround : ∀ a, (E a).ground.μ = μ) (H : ℝ≥0)
    (b G : (a : A) → Fin (N a) → ℝ) (hb : ∀ a i, 0 < b a i) (hG : ∀ a i, 0 < G a i)
    (hrow : ∀ a i z, z ∈ instanceArgumentDomain →
      ∑ j, ((E a).mind.amplitude z (.inr (.inl i)) j) ^ 2 ≤ G a i ^ 2)
    (bar : A → ℝ) (lo hi : Ω → (a : A) → ℝ → Fin (N a) → ℝ)
    (common : Set Ω) (q : ℝ) (hcommon : μ.real common ≤ q)
    (targetConvolutionEnvelope : ∀ ω, ω ∉ common → ∀ a t, t ∈ Icc (0 : ℝ) H → ∀ i,
      lo ω a t i ≤ ((E a).supportHistory ω).targetConv i t ∧
      ((E a).supportHistory ω).targetConv i t ≤ hi ω a t i) :
    μ.real {ω | ¬ ∀ a t, t ∈ Icc (0 : ℝ) H →
      {i | bar a + 2 * b a i ≤ lo ω a t i} ⊆ (E a).aware ω t (bar a) ∧
      (E a).aware ω t (bar a) ⊆ {i | bar a - 2 * b a i ≤ hi ω a t i}} ≤
      q + ∑ a, ∑ i, 2 * Real.exp (-(b a i)^2 / (2 * ((G a i)^2 * H))) := by
  let bad (a : A) : Set Ω := {ω | ∃ t ∈ Icc (0 : ℝ) H, ∃ i,
    2 * b a i < |((E a).supportHistory ω).x t i -
      ((E a).supportHistory ω).targetConv i t|}
  have hbad (a : A) : μ.real (bad a) ≤
      ∑ i, 2 * Real.exp (-(b a i)^2 / (2 * ((G a i)^2 * H))) := by
    rw [← sameGround a]
    exact (E a).support_history_failure_bound H (b a) (G a) (hb a) (hG a) (hrow a)
  apply (measureReal_mono (μ := μ) (s₂ := common ∪ ⋃ a, bad a) ?_).trans
    (common_failure_bound μ common bad q _ hcommon hbad)
  intro ω hω
  by_contra hn
  have hc : ω ∉ common := fun h ↦ hn (Or.inl h)
  have he (a : A) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Fin (N a)) :
      |((E a).supportHistory ω).x t i - ((E a).supportHistory ω).targetConv i t| ≤ 2 * b a i := by
    by_contra h
    exact hn (Or.inr (mem_iUnion.mpr ⟨a,t,ht,i,lt_of_not_ge h⟩))
  apply hω
  intro a t ht
  constructor <;> intro i hmem <;>
    have hen := targetConvolutionEnvelope ω hc a t ht i <;>
    have herr := abs_le.mp (he a t ht i)
  · change bar a ≤ ((E a).supportHistory ω).x t i
    change bar a + 2 * b a i ≤ lo ω a t i at hmem
    linarith [hen.1,herr.1]
  · change bar a ≤ ((E a).supportHistory ω).x t i at hmem
    change bar a - 2 * b a i ≤ hi ω a t i
    linarith [hen.2,herr.2]

end
end MindFormal.Awareness
