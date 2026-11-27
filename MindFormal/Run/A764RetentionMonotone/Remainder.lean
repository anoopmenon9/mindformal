import MindFormal.Run.GivenHistoryDynamics.Trace
import MindFormal.Tools.A764RetentionMonotone.Modes
set_option linter.style.header false

/-! D4's initial-profile remainder on the actual native run.

On every complete native experiment of EQUATIONS' mind (`History`: its own run
with every writer, value, trace, pool term and native event; activity reflected at
zero only), after a delay `d` from any onset `p` the trace minus the convolution
of the actual activity over the delay is exactly `e^{-λd} r(λ, p)`
(`native_remainder`); the raw trace keeps that convolution. A nonnegative linear
read of the remainders is therefore a finite positive exponential mixture whose
atoms are the trace rates `λ ∈ Λ`, pathwise (`remainderRead_spectrum`) and, for
finite reads, in mean (`remainderRead_mean_spectrum`); a linear read of the
remainders is a positive mixture exactly when every rate's weight times its trace
at the onset is nonnegative (`remainderRead_mixture_iff`). -/

namespace MindFormal.A764RetentionMonotone
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld GivenCompleteHistory
  GivenHistoryDynamics
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

/-- A trace rate `λ`, a positive decay rate by admission. -/
def traceRate (a : A) (l : Λ a) : ℝ≥0 :=
  ⟨(E.observed.member a).rate l, ((E.admitted a).rate_positive l).le⟩

@[simp] theorem traceRate_coe (a : A) (l : Λ a) :
    (traceRate E a l : ℝ) = (E.observed.member a).rate l := rfl

/-- D4's initial-profile remainder after delay `d` from onset `p`: the actual trace
minus `λ ∫_p^{p+d} e^{-λ(p+d-s)} x(s) ds`, the convolution of the actual activity. -/
def remainder (a : A) (j : Fin (N a)) (l : Λ a) (p d : ℝ≥0) (ω : Ω) : ℝ :=
  mindTrace (E.observed.path a (p + d) ω) j l -
    (E.observed.member a).rate l * ∫ s in (p : ℝ)..((p + d : ℝ≥0) : ℝ),
      Real.exp (-(E.observed.member a).rate l * (((p + d : ℝ≥0) : ℝ) - s)) *
        mindActivity (state E.observed a ω s) j

/-- **The remainder decays exactly.** On the actual run, after any delay from any
onset, `r(λ, p + d) - λ ∫_p^{p+d} e^{-λ(p+d-s)} x(s) ds = e^{-λd} r(λ, p)`. -/
theorem native_remainder : ∀ᵐ ω ∂μ, ∀ a (j : Fin (N a)) (l : Λ a) (p d : ℝ≥0),
    remainder E a j l p d ω =
      Real.exp (-((traceRate E a l : ℝ) * d)) * mindTrace (E.observed.path a p ω) j l := by
  filter_upwards [trace_convolution E] with ω hω a j l p d
  have h1 := hω a j l (p + d)
  have h2 := hω a j l p
  have hxc : Continuous fun s ↦ mindActivity (state E.observed a ω s) j :=
    (continuous_apply _).comp (state_continuous E a ω)
  have hint : ∀ u v : ℝ, IntervalIntegrable
      (fun s ↦ Real.exp (-(E.observed.member a).rate l * (((p + d : ℝ≥0) : ℝ) - s)) *
        mindActivity (state E.observed a ω s) j) volume u v :=
    fun u v ↦ (by fun_prop : Continuous _).intervalIntegrable u v
  have hK : ∫ s in (0 : ℝ)..(p : ℝ),
        Real.exp (-(E.observed.member a).rate l * (((p + d : ℝ≥0) : ℝ) - s)) *
          mindActivity (state E.observed a ω s) j =
      Real.exp (-(E.observed.member a).rate l * d) * ∫ s in (0 : ℝ)..(p : ℝ),
        Real.exp (-(E.observed.member a).rate l * ((p : ℝ) - s)) *
          mindActivity (state E.observed a ω s) j := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  unfold remainder
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 p)
    (hint p ((p + d : ℝ≥0) : ℝ)), hK, h2]
  rw [traceRate_coe]
  have he : Real.exp (-(E.observed.member a).rate l * ((p + d : ℝ≥0) : ℝ)) =
      Real.exp (-((E.observed.member a).rate l * d)) *
        Real.exp (-(E.observed.member a).rate l * p) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [he, show -(E.observed.member a).rate l * (d : ℝ) =
    -((E.observed.member a).rate l * d) by ring]
  ring

theorem integral_sum_dirac_index {ι : Type*} (S : Finset ι) (r : ι → ℝ≥0) (w : ι → ℝ≥0∞)
    (hw : ∀ i, w i ≠ ⊤) (f : ℝ≥0 → ℝ) :
    ∫ z, f z ∂(∑ i ∈ S, w i • Measure.dirac (r i)) = ∑ i ∈ S, (w i).toReal * f (r i) := by
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by finiteness)).smul_measure (hw i)

theorem isFiniteMeasure_sum_dirac_index {ι : Type*} (S : Finset ι) (r : ι → ℝ≥0) (w : ι → ℝ) :
    IsFiniteMeasure (∑ i ∈ S, ENNReal.ofReal (w i) • Measure.dirac (r i)) := by
  constructor
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun z _ ↦ ENNReal.ofReal_lt_top

/-- A nonnegative linear read of the remainders of content `j` from onset `p`. -/
def remainderRead (a : A) (j : Fin (N a)) (wt : Λ a → ℝ) (p : ℝ≥0) (ω : Ω) (d : ℝ) : ℝ :=
  ∑ l, wt l * remainder E a j l p d.toNNReal ω

/-- **A nonnegative linear read of the remainders has a finite positive spectrum**,
pathwise: its atoms are the trace rates, with weights `w_λ r(λ, p) ≥ 0`. -/
theorem remainderRead_spectrum : ∀ᵐ ω ∂μ, ∀ a (j : Fin (N a)) (wt : Λ a → ℝ),
    (∀ l, 0 ≤ wt l) → ∀ p : ℝ≥0,
      TauCeti.RepresentsLaplace
        (∑ l, ENNReal.ofReal (wt l * mindTrace (E.observed.path a p ω) j l) •
          Measure.dirac (traceRate E a l))
        (remainderRead E a j wt p ω) := by
  filter_upwards [native_remainder E, E.observed.physical] with ω hω hph a j wt hwt p
  refine ⟨isFiniteMeasure_sum_dirac_index _ _ _, fun d hd ↦ ?_⟩
  rw [TauCeti.laplaceTransform,
    integral_sum_dirac_index _ _ _ (fun _ ↦ ENNReal.ofReal_ne_top)]
  unfold remainderRead
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hω a j l p d.toNNReal, Real.coe_toNNReal d hd,
    ENNReal.toReal_ofReal (mul_nonneg (hwt l) ((hph a p).2 j l))]
  ring_nf

/-- **In mean.** For a finite read (traces at the onset integrable) the expected
nonnegative linear read of the remainders is the finite positive mixture with
atoms at the trace rates and weights `w_λ E r(λ, p)`. -/
theorem remainderRead_mean_spectrum (a : A) (j : Fin (N a)) {wt : Λ a → ℝ}
    (hwt : ∀ l, 0 ≤ wt l) (p : ℝ≥0)
    (hfin : ∀ l, Integrable (fun ω ↦ mindTrace (E.observed.path a p ω) j l) μ) :
    TauCeti.RepresentsLaplace
      (∑ l, ENNReal.ofReal (wt l * ∫ ω, mindTrace (E.observed.path a p ω) j l ∂μ) •
        Measure.dirac (traceRate E a l))
      (fun d ↦ ∫ ω, remainderRead E a j wt p ω d ∂μ) := by
  refine ⟨isFiniteMeasure_sum_dirac_index _ _ _, fun d hd ↦ ?_⟩
  beta_reduce
  have hnn : ∀ l, 0 ≤ ∫ ω, mindTrace (E.observed.path a p ω) j l ∂μ := fun l ↦
    integral_nonneg_of_ae (by
      filter_upwards [E.observed.physical] with ω hph using (hph a p).2 j l)
  rw [TauCeti.laplaceTransform,
    integral_sum_dirac_index _ _ _ (fun _ ↦ ENNReal.ofReal_ne_top)]
  have hae : (fun ω ↦ remainderRead E a j wt p ω d) =ᵐ[μ] fun ω ↦
      ∑ l, wt l * (Real.exp (-((traceRate E a l : ℝ) * d)) *
        mindTrace (E.observed.path a p ω) j l) := by
    filter_upwards [native_remainder E] with ω hω
    unfold remainderRead
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hω a j l p d.toNNReal, Real.coe_toNNReal d hd]
  rw [integral_congr_ae hae, integral_finsetSum _ (fun l _ ↦
    ((hfin l).const_mul _).const_mul _)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, ENNReal.toReal_ofReal (mul_nonneg (hwt l) (hnn l))]
  ring_nf

theorem IsMixture.congr {F G : ℝ → ℝ} (h : ∀ d, 0 ≤ d → F d = G d) :
    IsMixture F ↔ IsMixture G := by
  constructor <;> rintro ⟨ρ, hρ, hF⟩ <;> refine ⟨ρ, hρ, fun d hd ↦ ?_⟩
  · rw [← h d hd, hF d hd]
  · rw [h d hd, hF d hd]

/-- **A linear read of the remainders is a positive mixture exactly when its rates'
weights are nonnegative**: pathwise, `∑_λ w_λ (remainder)_λ` is a positive
exponential mixture over delay exactly when `w_λ r(λ, p) ≥ 0` for every trace
rate, the rates being distinct by admission. -/
theorem remainderRead_mixture_iff : ∀ᵐ ω ∂μ, ∀ a (j : Fin (N a)) (wt : Λ a → ℝ) (p : ℝ≥0),
    IsMixture (remainderRead E a j wt p ω) ↔
      ∀ l, 0 ≤ wt l * mindTrace (E.observed.path a p ω) j l := by
  filter_upwards [native_remainder E] with ω hω a j wt p
  have hinj : Function.Injective (traceRate E a) := fun l l' h ↦
    (E.admitted a).rate_distinct (by simpa only [traceRate_coe] using congrArg NNReal.toReal h)
  rw [← finite_sum_mixture_iff hinj]
  refine IsMixture.congr fun d hd ↦ ?_
  unfold remainderRead
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hω a j l p d.toNNReal, Real.coe_toNNReal d hd]
  ring_nf

end
end MindFormal.A764RetentionMonotone
