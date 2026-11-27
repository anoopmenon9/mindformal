import MindFormal.Chapters.Ch14.RecordTotalVariation
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The particular finite marked-stream preparation in 08.18.6.
The count, finite time array, finite mark array and initial mixture all
live in one probability space. The response kernel remains supplied. -/
namespace MindFormal.RefreshStream
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

variable {J : Type*} [MeasurableSpace J]

/-- Uniform time in the source's observation interval [0,2]. -/
def timeLaw : Measure ℝ := (1/2 : ℝ≥0∞) • volume.restrict (Icc (0:ℝ) 2)

instance timeLaw_probability : IsProbabilityMeasure timeLaw := by
  constructor
  norm_num [timeLaw,Measure.smul_apply,Measure.restrict_apply,Real.volume_Icc]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The source's perturbed initial-post distribution. -/
def initialLaw (eps : ℝ≥0) (b : J) (mu : Measure J) : Measure J :=
  ENNReal.ofReal (1-(eps:ℝ)) • Measure.dirac b+ENNReal.ofReal (eps:ℝ) • mu

theorem initialLaw_probability (eps : ℝ≥0) (he : eps ≤ 1) (b : J)
    (mu : Measure J) [IsProbabilityMeasure mu] : IsProbabilityMeasure (initialLaw eps b mu) := by
  constructor
  have h : 0 ≤ 1-(eps:ℝ) := sub_nonneg.mpr (by exact_mod_cast he)
  simp only [initialLaw,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add h eps.coe_nonneg]
  norm_num

/-- Conditional on n refreshes, an initial mark and two independent
finite product arrays. The time array is uniform and the refresh marks are iid mu. -/
abbrev Fibre (J : Type*) (n : ℕ) := J × (Fin n → ℝ) × (Fin n → J)

abbrev Sample (J : Type*) := Σ n : ℕ,Fibre J n

def fibreLaw (eps : ℝ≥0) (b : J) (mu : Measure J) (n : ℕ) : Measure (Fibre J n) :=
  (initialLaw eps b mu).prod
    ((Measure.pi (fun _ : Fin n ↦ timeLaw)).prod (Measure.pi (fun _ : Fin n ↦ mu)))

theorem fibreLaw_probability (eps : ℝ≥0) (he : eps ≤ 1) (b : J)
    (mu : Measure J) [IsProbabilityMeasure mu] (n : ℕ) :
    IsProbabilityMeasure (fibreLaw eps b mu n) := by
  let := initialLaw_probability eps he b mu
  unfold fibreLaw
  infer_instance

theorem timeLaw_in_window : ∀ᵐ t ∂timeLaw,t ∈ Icc (0:ℝ) 2 := by
  rw [ae_iff]
  change timeLaw (Icc (0:ℝ) 2)ᶜ = 0
  rw [timeLaw,Measure.smul_apply,Measure.restrict_apply measurableSet_Icc.compl]
  simp

/-- Conditional times really lie in the observation interval. The
product construction, rather than a supplied desired time array, establishes this. -/
theorem fibre_times_in_window (eps : ℝ≥0) (he : eps ≤ 1) (b : J)
    (mu : Measure J) [IsProbabilityMeasure mu] (n : ℕ) :
    ∀ᵐ p ∂fibreLaw eps b mu n,∀ i,p.2.1 i ∈ Icc (0:ℝ) 2 := by
  let := initialLaw_probability eps he b mu
  have ha : ∀ᵐ a ∂Measure.pi (fun _ : Fin n ↦ timeLaw),∀ i,a i ∈ Icc (0:ℝ) 2 :=
    ae_all_iff.mpr fun i ↦
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ timeLaw) (i := i)) timeLaw_in_window
  have hpair := (measurePreserving_fst
    (μ := Measure.pi (fun _ : Fin n ↦ timeLaw))
    (ν := Measure.pi (fun _ : Fin n ↦ mu))).quasiMeasurePreserving.ae ha
  have hlast := measurePreserving_snd (μ := initialLaw eps b mu)
    (ν := (Measure.pi (fun _ : Fin n ↦ timeLaw)).prod (Measure.pi (fun _ : Fin n ↦ mu)))
  exact hlast.quasiMeasurePreserving.ae hpair

/-- This is the sigma-space inclusion for one finite packet. -/
theorem packet_measurable (n : ℕ) : Measurable (Sigma.mk n : Fibre J n → Sample J) := by
  apply Measurable.of_le_map
  exact iInf_le _ n

/-- Full rate-eps finite-window Poisson preparation. The n-th component
has exactly the Poisson(2*eps) atom weight. No count or history is supplied. -/
def coupling (eps : ℝ≥0) (b : J) (mu : Measure J) : Measure (Sample J) :=
  Measure.sum (fun n ↦ (poissonMeasure (2*eps)) {n} •
    Measure.map (Sigma.mk n) (fibreLaw eps b mu n))

theorem coupling_probability (eps : ℝ≥0) (he : eps ≤ 1) (b : J)
    (mu : Measure J) [IsProbabilityMeasure mu] : IsProbabilityMeasure (coupling eps b mu) := by
  constructor
  rw [coupling,Measure.sum_apply _ MeasurableSet.univ]
  have hall (n : ℕ) :
      ((poissonMeasure (2*eps)) {n} • Measure.map (Sigma.mk n) (fibreLaw eps b mu n)) univ =
        (poissonMeasure (2*eps)) {n} := by
    let := fibreLaw_probability eps he b mu n
    rw [Measure.smul_apply,Measure.map_apply (packet_measurable n) MeasurableSet.univ]
    simp
  simp_rw [hall]
  have htotal : (poissonMeasure (2*eps)) univ = 1 := measure_univ
  rw [poissonMeasure,Measure.sum_apply _ MeasurableSet.univ] at htotal
  simpa only [poissonMeasure_singleton,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _),mul_one] using htotal

/-- Read the latest eligible refresh, retaining the initial post if
there has been no refresh yet. Comparing times makes the result independent
of the array's enumeration whenever its times are distinct. -/
def step {n : ℕ} (t : ℝ) (p : Fibre J n) (s : ℝ × J) (i : Fin n) : ℝ × J :=
  if p.2.1 i ≤ t ∧ s.1 ≤ p.2.1 i then (p.2.1 i,p.2.2 i) else s

def value {n : ℕ} (t : ℝ) (p : Fibre J n) : J :=
  ((List.finRange n).foldl (step t p) (-1,p.1)).2

/-- Every finite evaluation is measurable. The finite conditional
comparisons depend on times and not on the response to the stream. -/
theorem fold_measurable {n : ℕ} (t : ℝ) (l : List (Fin n))
    (s : Fibre J n → ℝ × J) (hs : Measurable s) :
    Measurable (fun p ↦ l.foldl (step t p) (s p)) := by
  induction l generalizing s with
  | nil => exact hs
  | cons i rest ih =>
    apply ih
    unfold step
    exact Measurable.ite
      ((measurableSet_le ((measurable_pi_apply i).comp measurable_snd.fst) measurable_const).inter
        (measurableSet_le hs.fst ((measurable_pi_apply i).comp measurable_snd.fst)))
      (((measurable_pi_apply i).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd.snd)) hs

theorem value_measurable {n : ℕ} (t : ℝ) : Measurable (value (J := J) (n := n) t) :=
  (fold_measurable t (List.finRange n) (fun p ↦ (-1,p.1))
    (measurable_const.prodMk measurable_fst)).snd

/-- The actual finite history map, on the product sigma-algebra of
all declared read times. The same packet supplies every time jointly. -/
def stream (p : Sample J) : Icc (0:ℝ) 2 → J := fun t ↦ value t p.2

theorem stream_measurable : Measurable (stream (J := J)) := by
  apply Measurable.of_le_map
  change _ ≤ MeasurableSpace.map stream (⨅ n,MeasurableSpace.map (Sigma.mk n) inferInstance)
  rw [MeasurableSpace.map_iInf]
  apply le_iInf
  intro n
  rw [MeasurableSpace.map_comp]
  exact (show Measurable (fun p : Fibre J n ↦ stream (Sigma.mk n p)) from
    measurable_pi_iff.mpr fun t : Icc (0:ℝ) 2 ↦
      value_measurable (J := J) (n := n) (t:ℝ)).le_map

omit [MeasurableSpace J] in
/-- With no refresh, all read times use the exact initial post. -/
theorem zero_refresh_value (p : Fibre J 0) (t : ℝ) : value t p = p.1 := rfl

omit [MeasurableSpace J] in
theorem zero_refresh_stream (p : Fibre J 0) : stream ⟨0,p⟩ = fun _ ↦ p.1 := rfl

end
end MindFormal.RefreshStream
