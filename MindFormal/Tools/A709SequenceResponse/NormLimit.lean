import MindFormal.Tools.KernelResponse

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709SequenceResponse
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology KernelPoisson
open scoped BigOperators

variable {X 𝒱 : Type*} [MeasurableSpace X]
  [SeminormedAddCommGroup 𝒱] [NormedSpace ℝ 𝒱]

/-- Partial sums in the declared normed function representation. A
seminormed realization also permits actual representatives of a normed
quotient: no continuous point evaluation or pointwise infinite sum is used. -/
def partialSum (u : ℕ → 𝒱) (n : ℕ) : 𝒱 := ∑ j ∈ Finset.range n, u j

omit [NormedSpace ℝ 𝒱] in
theorem term_tendsto_zero {u : ℕ → 𝒱} {H : 𝒱}
    (h : Tendsto (partialSum u) atTop (𝓝 H)) : Tendsto u atTop (𝓝 0) := by
  have hs := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simpa only [Function.comp_def, partialSum, Finset.sum_range_succ,
    add_sub_cancel_left, sub_self] using hs

/-- The actual kernel graph at the measure used by the response, not
merely at the original invariant law. Its domain requires integrability
inside P x for ρ-almost every x. This does not impose the stronger joint
absolute integrability under P ∘ ρ. Representative identities therefore
use the actual kernel versions on the support needed by the response. -/
def kernelGraph (P : Kernel X X) (ρ : Measure X)
    (read : 𝒱 →ₗ[ℝ] (X → ℝ)) (f h : 𝒱) : Prop :=
  (∀ᵐ x ∂ρ, Integrable (read f) (P x)) ∧
    (read h) =ᵐ[ρ] fun x ↦ ∫ y, read f y ∂P x

/-- The printed compatibility of the chosen norm with the kernel limit,
only along these partial sums. Whenever actual kernel images of those
sums converge in the norm, their limit realizes the actual kernel image
of H, with its required integrability. No particular image limit, Poisson
equation, bound, convergence rate or response is supplied. A closed kernel
graph is sufficient (proved below), but global closedness/continuity is
not required by this contract. -/
def CompatibleLimit (P : Kernel X X) (ρ : Measure X)
    (read : 𝒱 →ₗ[ℝ] (X → ℝ)) (u : ℕ → 𝒱) (H : 𝒱) : Prop :=
  ∀ (v : ℕ → 𝒱) (V : 𝒱),
    (∀ n, kernelGraph P ρ read (partialSum u n) (v n)) →
    Tendsto v atTop (𝓝 V) → kernelGraph P ρ read H V

/-- A standard closed-operator realization discharges the sequence-local
compatibility. The graph here is defined using actual kernel integrals. -/
theorem compatible_of_closed_graph (P : Kernel X X) (ρ : Measure X)
    (read : 𝒱 →ₗ[ℝ] (X → ℝ)) (u : ℕ → 𝒱) (H : 𝒱)
    (hs : Tendsto (partialSum u) atTop (𝓝 H))
    (hc : IsClosed {p : 𝒱 × 𝒱 | kernelGraph P ρ read p.1 p.2}) :
    CompatibleLimit P ρ read u H := by
  intro v V hv hV
  exact hc.mem_of_tendsto (x := (H, V)) (f := fun n ↦ (partialSum u n, v n))
    (hs.prodMk_nhds hV) (Eventually.of_forall hv)

/-- The actual finite telescope; all finite integrals exist because the
event's centered seed is bounded. No infinite-series interchange occurs. -/
theorem finite_telescoping (P : Kernel X X) [IsMarkovKernel P]
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (bg : ∀ x, ‖g x‖ ≤ C)
    (n : ℕ) (x : X) :
    (∑ j ∈ Finset.range n, term P g j x) -
      (∫ y, ∑ j ∈ Finset.range n, term P g j y ∂P x) = g x - term P g n x := by
  have hi (j : ℕ) : Integrable (term P g j) (P x) :=
    MinorizedInvariant.bounded_integrable _ (term_measurable P hg j)
      (term_bound P bg j)
  rw [integral_finsetSum _ (fun j _ ↦ hi j)]
  simp_rw [← term_succ P hg bg]
  have h₁ := Finset.sum_range_succ (fun j ↦ term P g j x) n
  have h₂ := Finset.sum_range_succ' (fun j ↦ term P g j x) n
  have h₀ : term P g 0 x = g x := integral_dirac' _ _ hg.stronglyMeasurable
  rw [h₀] at h₂
  linarith

/-- Linearity of the representation identifies each *finite* sum with
the actual kernel iterates. No topology on point evaluation is assumed. -/
theorem read_partial (read : 𝒱 →ₗ[ℝ] (X → ℝ)) (u : ℕ → 𝒱)
    (P : Kernel X X) (g : X → ℝ)
    (hu : ∀ j, read (u j) = term P g j) (n : ℕ) (x : X) :
    read (partialSum u n) x = ∑ j ∈ Finset.range n, term P g j x := by
  simp only [partialSum, map_sum, Finset.sum_apply, hu]

/-- The norm-space images of all finite kernel sums are constructed by
telescoping; they are not part of the compatibility hypotheses. -/
theorem partial_kernel_graph (P : Kernel X X) [IsMarkovKernel P]
    (ρ : Measure X)
    (read : 𝒱 →ₗ[ℝ] (X → ℝ)) (u : ℕ → 𝒱)
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (bg : ∀ x, ‖g x‖ ≤ C)
    (hu : ∀ j, read (u j) = term P g j) (n : ℕ) :
    kernelGraph P ρ read (partialSum u n) (partialSum u n - u 0 + u n) := by
  refine ⟨Eventually.of_forall fun x ↦ ?_, Eventually.of_forall fun x ↦ ?_⟩
  · have hi (j : ℕ) : Integrable (term P g j) (P x) :=
      MinorizedInvariant.bounded_integrable _ (term_measurable P hg j)
        (term_bound P bg j)
    have he : read (partialSum u n) = fun x ↦ ∑ j ∈ Finset.range n, term P g j x :=
      funext (read_partial read u P g hu n)
    rw [he]
    exact integrable_finsetSum _ (fun j _ ↦ hi j)
  · have ht := finite_telescoping P hg bg n x
    have hz : term P g 0 x = g x := integral_dirac' _ _ hg.stronglyMeasurable
    simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, read_partial read u P g hu,
      hu] at ⊢
    rw [hz]
    linarith

/-- Norm convergence makes the final term vanish. Passing the constructed
finite kernel images through the norm's actual-operation compatibility
then derives the Poisson identity at ρ. H is the represented norm limit;
it is never identified with a pointwise real tsum. -/
theorem poisson_of_norm_limit (P : Kernel X X) [IsMarkovKernel P]
    (ρ : Measure X)
    (read : 𝒱 →ₗ[ℝ] (X → ℝ)) (u : ℕ → 𝒱) (H : 𝒱)
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (bg : ∀ x, ‖g x‖ ≤ C)
    (hu : ∀ j, read (u j) = term P g j)
    (hs : Tendsto (partialSum u) atTop (𝓝 H))
    (hc : CompatibleLimit P ρ read u H) :
    Tendsto u atTop (𝓝 0) ∧ (∀ᵐ x ∂ρ, Integrable (read H) (P x)) ∧
      (fun x ↦ read H x - ∫ y, read H y ∂P x) =ᵐ[ρ] g := by
  have ht := term_tendsto_zero hs
  have hv : Tendsto (fun n ↦ partialSum u n - u 0 + u n) atTop (𝓝 (H - u 0)) := by
    simpa only [add_zero] using (hs.sub tendsto_const_nhds).add ht
  obtain ⟨hi, he⟩ := hc _ _ (partial_kernel_graph P ρ read u hg bg hu) hv
  refine ⟨ht, hi, ?_⟩
  filter_upwards [he] with x hx
  have hz : read (u 0) x = g x := by
    rw [hu]
    exact integral_dirac' _ _ hg.stronglyMeasurable
  have hd : read (H - u 0) x = read H x - read (u 0) x := by simp
  rw [hd, hz] at hx
  linarith

end
end MindFormal.A709SequenceResponse
