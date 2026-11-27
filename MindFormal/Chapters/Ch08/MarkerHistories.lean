import MindFormal.Chapters.Ch08.MarkerOccupation
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The promised, unexpected and no-award histories, compared through their
whole native marker-context records. Index zero is the promised history. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace MarkerHistories
open MarkerOccupation
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem compare (C : Fin 3 → StateLearning Ω N n T Λ J)
    (hC : ∀ r, (C r).Contained) (hu : ∀ r, (C r).control.εu = 0)
    (mu : Measure Ω) (hmu : ∀ r, (C r).run.data.μ = mu)
    (K : Fin 3 → ℕ) {H : ℝ} (hH : 0 < H) (dstream epsstream : Fin 3 → ℝ)
    (label : (r : Fin 3) → Ω → Fin (K r) → Fin N)
    (center : (r : Fin 3) → Ω → Fin (K r) → ℝ)
    (radius : (r : Fin 3) → Fin (K r) → ℝ) (hradius : ∀ r q, 0 ≤ radius r q)
    (w : ∀ r z, z ∈ (C r).run.good → ∀ q, LearningWindowMargins (C r).run z (label r z q)
      (center r z q-radius r q) (center r z q+radius r q))
    (initial : ∀ r z (hz : z ∈ (C r).run.good) (h : 0 < K r),
      (w r z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ r z (hz : z ∈ (C r).run.good) (q : Fin (K r)) (h : q.val+1 < K r),
      (w r z hz ⟨q.val+1,h⟩).phase ≤ center r z q-radius r q+(C r).run.data.pause false ∧
      center r z q+radius r q+(C r).run.data.pause false ≤
        center r z ⟨q.val+1,h⟩+radius r ⟨q.val+1,h⟩)
    (world : Fin 3 → Set Ω) (hworld : ∀ r, MeasurableSet (world r))
    (world_mass : ∀ r, 1-epsstream r ≤ mu.real (world r))
    (stream : Fin 3 → Ω → Set ℝ)
    (stream_measurable : ∀ r z, MeasurableSet (stream r z))
    (stream_finite : ∀ r z, volume (stream r z) ≠ ⊤)
    (stream_duration : ∀ r z, volume.real (stream r z) ≤ dstream r)
    (marker : Fin 3 → Ω → (ℕ → ActionSlot (Fin N)) → ℝ → ℝ)
    (reference : Fin 3 → Ω → ℝ → ℝ)
    (actual_integrable : ∀ r z,
      IntervalIntegrable (marker r z (fun k ↦ (C r).run.record k z)) volume 0 H)
    (reference_integrable : ∀ r z, IntervalIntegrable (reference r z) volume 0 H)
    (actual_range : ∀ r z hist t, t ∈ Icc 0 H → marker r z hist t ∈ Icc 0 1)
    (reference_range : ∀ r z t, t ∈ Icc 0 H → reference r z t ∈ Icc 0 1)
    (context_map : ∀ r z, z ∈ world r → ∀ hist : ℕ → ActionSlot (Fin N),
      (∀ q, (hist q.val).2 = Sum.inl (label r z q) ∧
        (hist q.val).1 ∈ Icc (center r z q-radius r q) (center r z q+radius r q)) →
      ∀ t ∈ Ioc 0 H,
        t ∉ ((⋃ q, Icc (center r z q-radius r q) (center r z q+radius r q)) ∪ stream r z) →
        marker r z hist t = reference r z t)
    (measured_integrable : ∀ r, Integrable (nativeFraction (C r) H (marker r)) mu)
    (prepared_integrable : ∀ r, Integrable (fun z ↦ fraction H (reference r z)) mu)
    (dstream_nonnegative : ∀ r, 0 ≤ dstream r)
    (occupation_margin : ∀ z, ∀ q : Fin 2,
      (2*(∑ k, radius q.succ k)+dstream q.succ)/H +
        (2*(∑ k, radius 0 k)+dstream 0)/H <
      fraction H (reference q.succ z)-fraction H (reference 0 z))
    (population_margin : ∀ q : Fin 2,
      (2*(∑ k, radius q.succ k)+dstream q.succ)/H +
        (2*(∑ k, radius 0 k)+dstream 0)/H +
        ((C q.succ).run.control.failure+epsstream q.succ) +
        ((C 0).run.control.failure+epsstream 0) <
      (∫ z, fraction H (reference q.succ z) ∂mu)-(∫ z, fraction H (reference 0 z) ∂mu)) :
    let good := ⋂ r, (C r).run.good ∩ world r
    let Etime := fun r ↦ (2*(∑ k, radius r k)+dstream r)/H
    MeasurableSet good ∧
    1-∑ r, ((C r).run.control.failure+epsstream r) ≤ mu.real good ∧
    (∀ᵐ z ∂mu, z ∈ good → ∀ r, (C r).experiment.OnOwnNoise z (C r).horizon) ∧
    (∀ z ∈ good, ∀ q : Fin 2,
      fraction H (reference q.succ z)-fraction H (reference 0 z)-Etime q.succ-Etime 0 ≤
        nativeFraction (C q.succ) H (marker q.succ) z-nativeFraction (C 0) H (marker 0) z ∧
      nativeFraction (C 0) H (marker 0) z < nativeFraction (C q.succ) H (marker q.succ) z) ∧
    (∀ q : Fin 2,
      (∫ z, fraction H (reference q.succ z) ∂mu)-(∫ z, fraction H (reference 0 z) ∂mu)-
        Etime q.succ-Etime 0-((C q.succ).run.control.failure+epsstream q.succ)-
        ((C 0).run.control.failure+epsstream 0) ≤
      (∫ z, nativeFraction (C q.succ) H (marker q.succ) z ∂mu)-
        (∫ z, nativeFraction (C 0) H (marker 0) z ∂mu) ∧
      (∫ z, nativeFraction (C 0) H (marker 0) z ∂mu) <
        (∫ z, nativeFraction (C q.succ) H (marker q.succ) z ∂mu)) := by
  classical
  intro good Etime
  have : IsProbabilityMeasure mu := by rw [← hmu 0]; infer_instance
  have arm (r) := native_time (C r) (hC r) (hu r) hH (label r) (center r) (radius r)
    (hradius r) (w r) (initial r) (next r) (world r) (hworld r)
    (by simpa only [hmu r] using world_mass r) (stream r) (stream_measurable r)
    (stream_finite r) (stream_duration r) (marker r) (reference r)
    (actual_integrable r) (reference_integrable r) (actual_range r) (reference_range r)
    (context_map r)
  have hm (r) : MeasurableSet ((C r).run.good ∩ world r) := (arm r).1
  have hf (r) : mu.real ((C r).run.good ∩ world r)ᶜ ≤
      (C r).run.control.failure+epsstream r := by
    have hp := (arm r).2.1
    rw [hmu r] at hp
    have hc := probReal_add_probReal_compl (μ := mu) (hm r)
    linarith
  have hgm : MeasurableSet good := MeasurableSet.iInter hm
  have hgf : mu.real goodᶜ ≤ ∑ r, ((C r).run.control.failure+epsstream r) := by
    change mu.real (⋂ r, (C r).run.good ∩ world r)ᶜ ≤ _
    rw [compl_iInter]
    exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun r _ ↦ hf r)
  have distance (r) (z) (hz : z ∈ (C r).run.good ∩ world r) :
      |nativeFraction (C r) H (marker r) z-fraction H (reference r z)| ≤ Etime r :=
    ((arm r).2.2.2 z hz).2
  have avg (r) : |(∫ z, nativeFraction (C r) H (marker r) z ∂mu)-
      (∫ z, fraction H (reference r z) ∂mu)| ≤
      Etime r+((C r).run.control.failure+epsstream r) :=
    mean_error mu _ (hm r) _ _ (measured_integrable r) (prepared_integrable r)
      (fun z ↦ fraction_range hH _ (actual_integrable r z) (actual_range r z _))
      (fun z ↦ fraction_range hH _ (reference_integrable r z) (reference_range r z))
      (div_nonneg (add_nonneg (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun k _ ↦ hradius r k)) (dstream_nonnegative r)) hH.le)
      (hf r) (distance r)
  refine ⟨hgm,?_,?_,?_,?_⟩
  · have hc := probReal_add_probReal_compl (μ := mu) hgm
    linarith
  · have own (r) : ∀ᵐ z ∂mu, z ∈ (C r).run.good ∩ world r →
        (C r).experiment.OnOwnNoise z (C r).horizon := by
      have h := (arm r).2.2.1
      rwa [hmu r] at h
    filter_upwards [ae_all_iff.mpr own] with z hz hzg r
    exact hz r (mem_iInter.mp hzg r)
  · intro z hz q
    have h0 := abs_le.mp (distance 0 z (mem_iInter.mp hz 0))
    have hq := abs_le.mp (distance q.succ z (mem_iInter.mp hz q.succ))
    have hp := occupation_margin z q
    change Etime q.succ+Etime 0 < _ at hp
    constructor <;> linarith [h0.2,hq.1]
  · intro q
    have h0 := abs_le.mp (avg 0)
    have hq := abs_le.mp (avg q.succ)
    have hp := population_margin q
    change Etime q.succ+Etime 0+_+_ < _ at hp
    constructor <;> linarith [h0.2,hq.1]

end MarkerHistories
end
end MindFormal
