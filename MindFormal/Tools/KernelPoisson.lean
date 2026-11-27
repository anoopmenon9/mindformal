import MindFormal.Tools.MinorizedObservables
set_option linter.style.header false

namespace MindFormal.KernelPoisson
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open MinorizedInvariant
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The n-step expected read under the actual kernel. -/
def term (κ : Kernel X X) (g : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  ∫ y, g y ∂power κ n x

theorem term_measurable (κ : Kernel X X) {g : X → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (term κ g n) := hg.stronglyMeasurable.integral_kernel.measurable

theorem term_bound (κ : Kernel X X) [IsMarkovKernel κ]
    {g : X → ℝ} {C : ℝ} (bound : ∀ x, ‖g x‖ ≤ C) (n : ℕ) (x : X) :
    ‖term κ g n x‖ ≤ C := by
  simpa [term, measureReal_def] using
    norm_integral_le_of_norm_le_const (μ := power κ n x) (Eventually.of_forall bound)

theorem power_dirac (κ : Kernel X X) (n : ℕ) (x : X) :
    iterate κ (Measure.dirac x) n = power κ n x := by
  rw [← power_comp]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact lintegral_dirac' _ (Kernel.measurable_coe _ hs)

theorem power_succ_right (κ : Kernel X X) (n : ℕ) :
    power κ (n + 1) = power κ n ∘ₖ κ := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    change κ ∘ₖ power κ (n + 1) = (κ ∘ₖ power κ n) ∘ₖ κ
    rw [ih, Kernel.comp_assoc]

/-- The observable recurrence uses every step of the original kernel. -/
theorem term_succ (κ : Kernel X X) [IsMarkovKernel κ]
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (bound : ∀ x, ‖g x‖ ≤ C)
    (n : ℕ) (x : X) : term κ g (n + 1) x = ∫ y, term κ g n y ∂κ x := by
  unfold term
  rw [power_succ_right]
  exact Kernel.integral_comp (bounded_integrable _ hg bound)

/-- Integrating a bounded read against a composed state law. -/
theorem integral_comp (κ : Kernel X X) [IsMarkovKernel κ]
    (π : Measure X) [IsProbabilityMeasure π]
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (bound : ∀ x, ‖g x‖ ≤ C) :
    (∫ y, g y ∂(κ ∘ₘ π)) = ∫ x, (∫ y, g y ∂κ x) ∂π := by
  rw [Measure.comp_eq_comp_const_apply]
  exact Kernel.integral_comp (bounded_integrable _ hg bound)

/-- Centered reads stay centered in every original iterate. -/
theorem term_centered (κ : Kernel X X) [IsMarkovKernel κ]
    (π : Measure X) [IsProbabilityMeasure π] (invariant : κ ∘ₘ π = π)
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (bound : ∀ x, ‖g x‖ ≤ C)
    (centered : (∫ x, g x ∂π) = 0) (n : ℕ) : (∫ x, term κ g n x ∂π) = 0 := by
  unfold term
  rw [← integral_comp (power κ n) π hg bound, power_comp,
    iterate_invariant κ π invariant, centered]

/-- The centered Poisson candidate is constructed as the full series. -/
def solution (κ : Kernel X X) (g : X → ℝ) (x : X) : ℝ := ∑' n, term κ g n x

/-- Summable uniform control justifies all series/integral interchanges.
The block-minorization theorem below supplies this control; it is not a
Poisson equation or an assumed centered solution. -/
theorem series (κ : Kernel X X) [IsMarkovKernel κ]
    (π : Measure X) [IsProbabilityMeasure π] (invariant : κ ∘ₘ π = π)
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (bound : ∀ x, ‖g x‖ ≤ C)
    (centered : (∫ x, g x ∂π) = 0)
    (b : ℕ → ℝ) (summable : Summable b)
    (majorant : ∀ n x, ‖term κ g n x‖ ≤ b n) :
    Measurable (solution κ g) ∧ (∀ x, ‖solution κ g x‖ ≤ ∑' n, b n) ∧
      (∫ x, solution κ g x ∂π) = 0 ∧
      ∀ x, solution κ g x - (∫ y, solution κ g y ∂κ x) = g x := by
  have hs (x) : Summable (fun n ↦ term κ g n x) :=
    summable.of_norm_bounded (fun n ↦ majorant n x)
  have hm : Measurable (solution κ g) := Measurable.tsum (fun n ↦ term_measurable κ hg n)
  have hb (x) : ‖solution κ g x‖ ≤ ∑' n, b n := by
    exact (norm_tsum_le_tsum_norm (hs x).norm).trans
      (Summable.tsum_le_tsum (fun n ↦ majorant n x) (hs x).norm summable)
  have exchange (μ : Measure X) [IsProbabilityMeasure μ] :
      (∫ x, solution κ g x ∂μ) = ∑' n, ∫ x, term κ g n x ∂μ := by
    exact (hasSum_integral_of_dominated_convergence (fun n _ ↦ b n)
      (fun n ↦ (term_measurable κ hg n).aestronglyMeasurable)
      (fun n ↦ Eventually.of_forall (majorant n))
      (Eventually.of_forall fun _ ↦ summable) (integrable_const _)
      (Eventually.of_forall fun x ↦ (hs x).hasSum)).tsum_eq.symm
  refine ⟨hm, hb, ?_, ?_⟩
  · rw [exchange]
    simp_rw [term_centered κ π invariant hg bound centered]
    exact tsum_zero
  · intro x
    rw [exchange]
    simp_rw [← term_succ κ hg bound]
    have he := (hs x).tsum_eq_zero_add
    have hz : term κ g 0 x = g x := by
      exact integral_dirac' _ _ hg.stronglyMeasurable
    rw [hz] at he
    change (∑' n, term κ g n x) - (∑' n, term κ g (n + 1) x) = _
    linarith

/-- OM1.3's bounded measurable centered Poisson series exists on the
complete state under exactly the entry's positive m-step minorization.
Both centering and the Poisson equation are conclusions. -/
theorem of_minorization (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positive : ε ≠ 0) (m : ℕ) (hm : 0 < m)
    (minor : ∀ x, ε • ν ≤ power κ m x)
    (π : Measure X) [IsProbabilityMeasure π] (invariant : κ ∘ₘ π = π)
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (bound : ∀ x, ‖g x‖ ≤ C)
    (centered : (∫ x, g x ∂π) = 0) :
    Measurable (solution κ g) ∧
      (∃ B, ∀ x, ‖solution κ g x‖ ≤ B) ∧
      (∫ x, solution κ g x ∂π) = 0 ∧
      ∀ x, solution κ g x - (∫ y, solution κ g y ∂κ x) = g x := by
  have hq0 : 0 ≤ (1 - ε).toReal := ENNReal.toReal_nonneg
  have hq1 : (1 - ε).toReal < 1 := by
    apply (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      ENNReal.one_ne_top).mpr
    exact ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) positive
  let b := fun n ↦ 2 * C * (1 - ε).toReal ^ (n / m)
  have hs : Summable b := (summable_geometric_blocks hq0 hq1 hm).mul_left (2 * C)
  have hb (n x) : ‖term κ g n x‖ ≤ b n := by
    have h := iterate_integral_bound_blocks κ ν ε hε m minor π invariant
      (Measure.dirac x) n hg bound
    rw [power_dirac, centered, sub_zero] at h
    exact h
  obtain ⟨hmeas, hbound, hcenter, hpoisson⟩ := series κ π invariant hg bound centered b hs hb
  exact ⟨hmeas, ⟨_, hbound⟩, hcenter, hpoisson⟩

end
end MindFormal.KernelPoisson
