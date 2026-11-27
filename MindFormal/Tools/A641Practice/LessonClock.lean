import Mathlib.Probability.Distributions.Binomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators unitInterval Topology ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def slotMass (p : ℝ) (N d : ℕ) : ℝ := (N.choose d:ℝ)*p^d*(1-p)^(N-d)
def lessonTail (p : ℝ) (m N : ℕ) : ℝ := ∑ d∈Finset.range m,slotMass p N d

theorem slot_mass_nonneg {p : ℝ} (hp : p∈Icc (0:ℝ) 1) (N d : ℕ) :
    0≤slotMass p N d := by
  have h0 := hp.1
  have h1 := sub_nonneg.mpr hp.2
  unfold slotMass
  positivity

theorem slot_mass_hasSum {p : ℝ} (hp : p∈Ioc (0:ℝ) 1) (d : ℕ) :
    HasSum (fun N ↦ slotMass p N d) (1/p) := by
  have hq : ‖1-p‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp.2)];linarith [hp.1]
  have hs : HasSum (fun n : ℕ ↦ ((n+d).choose d:ℝ)*(1-p)^n) (1/p^(d+1)) := by
    simpa only [sub_sub_cancel] using hasSum_choose_mul_geometric_of_norm_lt_one d hq
  have hc : p^d*(1/p^(d+1))=1/p := by
    rw [pow_succ]
    field_simp [hp.1.ne',pow_ne_zero d hp.1.ne']
  have hshift : HasSum (fun n ↦ slotMass p (n+d) d) (1/p) := by
    convert hs.mul_left (p^d) using 1
    · ext n
      dsimp [slotMass]
      rw [Nat.add_sub_cancel]
      ring
    · exact hc.symm
  have hzero : ∑ N∈Finset.range d,slotMass p N d=0 := by
    apply Finset.sum_eq_zero
    intro N hN
    simp [slotMass,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hN)]
  simpa only [hzero,zero_add] using (HasSum.sum_range_add (f:=fun N ↦ slotMass p N d) (k:=d) hshift)

theorem lesson_tail_hasSum {p : ℝ} (hp : p∈Ioc (0:ℝ) 1) (m : ℕ) :
    HasSum (lessonTail p m) ((m:ℝ)/p) := by
  change HasSum (fun N ↦ ∑ d∈Finset.range m,slotMass p N d) ((m:ℝ)/p)
  have hs := hasSum_sum (s:=Finset.range m) (fun d _ ↦ slot_mass_hasSum hp d)
  simpa only [lessonTail,Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_eq_mul_inv,one_mul] using hs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The full finite pattern law of independent Bernoulli lesson slots.
This is a sampling premise; neither a count law nor a waiting-time law is
assumed. Restriction to a finite prefix keeps all joint slot indicators. -/
structure BernoulliSlots (X : Ω → Set ℕ) (p : I) : Prop where
  measurable : Measurable X
  patterns : ∀ N,HasLaw (fun ω ↦ X ω∩Iio N) (setBernoulli (Iio N) p) μ

def lessonCount (X : Ω → Set ℕ) (N : ℕ) (ω : Ω) : ℕ := (X ω∩Iio N).ncard

omit [MeasurableSpace Ω] in
theorem lesson_count_mono (X : Ω → Set ℕ) (ω : Ω) : Monotone (fun N ↦ lessonCount X N ω) := by
  intro N M hNM
  exact Set.ncard_le_ncard (inter_subset_inter_right (X ω) (fun n hn ↦ hn.trans_le hNM))
    ((finite_Iio M).subset inter_subset_right)

namespace BernoulliSlots
variable {X : Ω → Set ℕ} {p : I} (h : BernoulliSlots (μ:=μ) X p)
include h

omit [IsProbabilityMeasure μ] in
theorem count_measurable (N : ℕ) : Measurable (lessonCount X N) := by
  unfold lessonCount
  apply measurable_ncard.comp
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun ω ↦ i∈X ω ∧ i<N)
  exact ((measurable_pi_apply i).comp h.measurable).and measurable_const

omit [IsProbabilityMeasure μ] in
theorem count_law (N : ℕ) : HasLaw (lessonCount X N) (binomial N p) μ := by
  exact (hasLaw_map (show AEMeasurable Set.ncard (setBernoulli (Iio N) p) by fun_prop)).comp (h.patterns N)

omit [IsProbabilityMeasure μ] in
theorem count_tail (m N : ℕ) : μ.real {ω | lessonCount X N ω<m}=lessonTail p m N := by
  rw [(h.count_law N).measureReal_eq (p:=fun k : ℕ ↦ k<m) (by measurability)]
  have he : {n : ℕ | n<m}=⋃ d∈Finset.range m,({d}:Set ℕ) := by ext n;simp
  rw [he,measureReal_biUnion_finset (by simp) (by simp)]
  simp only [binomial_real_singleton,lessonTail,slotMass]

/-- The number of slots up to the m-th usable lesson, including infinity
on a stream that never supplies it. Each not-yet-successful prefix pays
one further slot. This is the tail-count definition of the hitting time. -/
def waitingSlots (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' N : ℕ,if lessonCount X N ω<m then (1:ℝ≥0∞) else 0

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] h in
/-- On a stream whose m-th success first occurs at slot N, the constructed
hitting time is exactly N. Its laws below are consequences of sampling. -/
theorem waitingSlots_first (m N : ℕ) (ω : Ω)
    (hit : m≤lessonCount X N ω) (early : ∀ n<N,lessonCount X n ω<m) :
    waitingSlots (X:=X) m ω=(N:ℝ≥0∞) := by
  have he : (fun n : ℕ ↦ if lessonCount X n ω<m then (1:ℝ≥0∞) else 0)=
      (fun n : ℕ ↦ if n<N then (1:ℝ≥0∞) else 0) := by
    funext n
    by_cases hn : n<N
    · simp [hn,early n hn]
    · have hc := hit.trans (lesson_count_mono X ω (not_lt.mp hn))
      simp [hn,not_lt.mpr hc]
  unfold waitingSlots
  rw [he,tsum_eq_sum (s:=Finset.range N) (fun n hn ↦ by simpa using hn)]
  simp [Finset.filter_true_of_mem (fun n hn ↦ Finset.mem_range.mp hn)]

theorem expected_waitingSlots (hp : 0<(p:ℝ)) (m : ℕ) :
    (∫⁻ ω,waitingSlots (X:=X) m ω ∂μ)=ENNReal.ofReal ((m:ℝ)/(p:ℝ)) := by
  unfold waitingSlots
  rw [lintegral_tsum]
  · have ht (N : ℕ) : (∫⁻ ω,if lessonCount X N ω<m then (1:ℝ≥0∞) else 0 ∂μ)=
        ENNReal.ofReal (lessonTail p m N) := by
      have he : (fun ω ↦ if lessonCount X N ω<m then (1:ℝ≥0∞) else 0)=
          Set.indicator {ω | lessonCount X N ω<m} (fun _ ↦ (1:ℝ≥0∞)) := by ext ω;simp [Set.indicator]
      rw [he,lintegral_indicator (measurableSet_lt (h.count_measurable N) measurable_const),lintegral_one,Measure.restrict_apply_univ]
      rw [← ofReal_measureReal,h.count_tail]
    simp_rw [ht]
    rw [← ENNReal.ofReal_tsum_of_nonneg (f:=lessonTail (p:ℝ) m) (fun N ↦
      Finset.sum_nonneg (fun d _ ↦ slot_mass_nonneg p.property N d))
      (lesson_tail_hasSum ⟨hp,p.property.2⟩ m).summable]
    rw [(lesson_tail_hasSum ⟨hp,p.property.2⟩ m).tsum_eq]
  · intro N
    apply Measurable.aemeasurable
    exact Measurable.ite (measurableSet_lt (h.count_measurable N) measurable_const)
      measurable_const measurable_const

omit [IsProbabilityMeasure μ] in
theorem waitingSlots_measurable (m : ℕ) :
    Measurable (waitingSlots (X:=X) m) := by
  apply Measurable.tsum
  intro N
  exact Measurable.ite (measurableSet_lt (h.count_measurable N) measurable_const)
    measurable_const measurable_const

/-- Calendar time pays each sampled slot and the separate fixed costs.
The expectation follows from the constructed hitting time, including its
infinite-stream convention, rather than from an assumed waiting law. -/
theorem expected_calendar (hp : 0<(p:ℝ)) (m : ℕ)
    {duration preparation readTime : ℝ} (hd : 0≤duration)
    (hprep : 0≤preparation) (hread : 0≤readTime) :
    (∫⁻ ω,ENNReal.ofReal duration*waitingSlots (X:=X) m ω+
      ENNReal.ofReal preparation+ENNReal.ofReal readTime ∂μ)=
      ENNReal.ofReal (duration*((m:ℝ)/(p:ℝ))+preparation+readTime) := by
  rw [lintegral_add_right _ measurable_const,
    lintegral_add_right _ measurable_const,
    lintegral_const_mul _ (h.waitingSlots_measurable m),
    h.expected_waitingSlots hp m]
  simp only [lintegral_const,measure_univ,mul_one]
  rw [← ENNReal.ofReal_mul hd,
    ← ENNReal.ofReal_add (mul_nonneg hd (div_nonneg (Nat.cast_nonneg m) hp.le)) hprep,
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hd (div_nonneg (Nat.cast_nonneg m) hp.le)) hprep) hread]

end BernoulliSlots
end
end MindFormal.A641Practice
