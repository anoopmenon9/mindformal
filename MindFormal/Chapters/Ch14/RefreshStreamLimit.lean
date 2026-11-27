import MindFormal.Chapters.Ch14.RefreshStreamAgreement

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The zero-refresh limit and transfer use the source's fixed common
kernel. There is no parameter-dependent kernel construction in this file. -/
namespace MindFormal.RefreshStream
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

variable {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]

omit [MeasurableSingletonClass J] in
/-- The constructed packet has exactly the declared finite-window count law. -/
theorem count_atom (eps : ℝ≥0) (he : eps ≤ 1) (b : J)
    (mu : Measure J) [IsProbabilityMeasure mu] (k : ℕ) :
    coupling eps b mu {p | p.1=k} = (poissonMeasure (2*eps)) {k} := by
  have hs : MeasurableSet {p : Sample J | p.1=k} :=
    count_measurable (measurableSet_singleton k)
  rw [coupling,Measure.sum_apply _ hs]
  have h (n : ℕ) :
      Measure.map (Sigma.mk n) (fibreLaw eps b mu n) {p | p.1=k} = if n=k then 1 else 0 := by
    let := fibreLaw_probability eps he b mu n
    rw [Measure.map_apply (packet_measurable n) hs]
    by_cases hn : n=k <;> simp [hn]
  simp_rw [Measure.smul_apply,smul_eq_mul,h]
  simp

def error (eps : ℝ≥0) : ℝ := 1-(1-(eps:ℝ))*Real.exp (-2*(eps:ℝ))

theorem error_tendsto : Tendsto error (𝓝 0) (𝓝 0) := by
  have h : Continuous error := by unfold error; fun_prop
  simpa [error] using h.continuousAt.tendsto (x := (0:ℝ≥0))

/-- Convergence holds as epsilon tends to zero through the full
nonnegative parameter space; the probability restriction eps≤1 is automatic nearby. -/
theorem tv_tendsto (b : J) (mu : Measure J) [IsProbabilityMeasure mu] :
    Tendsto (fun eps : ℝ≥0 ↦ RecordTotalVariation.tv (law eps b mu)
      (Measure.dirac (fun _ ↦ b))) (𝓝 0) (𝓝 0) := by
  have hs : ∀ᶠ eps : ℝ≥0 in 𝓝 0,eps ≤ 1 :=
    (eventually_lt_nhds (show (0:ℝ≥0) < 1 by norm_num)).mono fun _ h ↦ h.le
  apply squeeze_zero' _ (hs.mono fun eps he ↦ tv_bound eps he b mu) error_tendsto
  filter_upwards [hs] with eps he
  let := law_probability eps he b mu
  exact RecordTotalVariation.nonneg _ _

/-- Epsilon zero gives the exact constant stream law, including all times jointly. -/
theorem law_zero (b : J) (mu : Measure J) [IsProbabilityMeasure mu] :
    law 0 b mu = Measure.dirac (fun _ ↦ b) := by
  let := law_probability 0 (by norm_num) b mu
  apply RecordTotalVariation.eq_of_zero
  apply le_antisymm _ (RecordTotalVariation.nonneg _ _)
  simpa using tv_bound 0 (by norm_num) b mu

/-- At epsilon one the agreement lower bound is allowed to be zero. -/
theorem tv_one (b : J) (mu : Measure J) [IsProbabilityMeasure mu] :
    RecordTotalVariation.tv (law 1 b mu) (Measure.dirac (fun _ ↦ b)) ≤ 1 := by
  simpa using tv_bound 1 le_rfl b mu

/-- The same supplied Markov response kernel acts on both histories.
Its measurability/Markov property is E, exactly as granted by the source. -/
theorem kernel_bound {Y : Type*} [MeasurableSpace Y]
    (kappa : Kernel (Icc (0:ℝ) 2 → J) Y) [IsMarkovKernel kappa]
    (eps : ℝ≥0) (he : eps ≤ 1) (b : J) (mu : Measure J) [IsProbabilityMeasure mu] :
    RecordTotalVariation.tv (kappa ∘ₘ law eps b mu)
      (kappa ∘ₘ Measure.dirac (fun _ ↦ b)) ≤ error eps := by
  let := law_probability eps he b mu
  exact (RecordTotalVariation.contraction kappa _ _).trans (tv_bound eps he b mu)

theorem kernel_tendsto {Y : Type*} [MeasurableSpace Y]
    (kappa : Kernel (Icc (0:ℝ) 2 → J) Y) [IsMarkovKernel kappa]
    (b : J) (mu : Measure J) [IsProbabilityMeasure mu] :
    Tendsto (fun eps : ℝ≥0 ↦ RecordTotalVariation.tv (kappa ∘ₘ law eps b mu)
      (kappa ∘ₘ Measure.dirac (fun _ ↦ b))) (𝓝 0) (𝓝 0) := by
  have hs : ∀ᶠ eps : ℝ≥0 in 𝓝 0,eps ≤ 1 :=
    (eventually_lt_nhds (show (0:ℝ≥0) < 1 by norm_num)).mono fun _ h ↦ h.le
  apply squeeze_zero' _ (hs.mono fun eps he ↦ kernel_bound kappa eps he b mu) error_tendsto
  filter_upwards [hs] with eps he
  let := law_probability eps he b mu
  exact RecordTotalVariation.nonneg _ _

end
end MindFormal.RefreshStream
