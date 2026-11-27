import MindFormal.Chapters.Ch07Concepts.FiniteProtocols
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! VI6.5–6: a time read of the original native record, with the finite
transition windows and the received-context discrepancy charged in time units. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace MarkerOccupation

def fraction (H : ℝ) (indicator : ℝ → ℝ) : ℝ := (∫ t in (0:ℝ)..H, indicator t) / H

theorem indicator_integrable (H c : ℝ) {A : Set ℝ} (hm : MeasurableSet A) :
    IntervalIntegrable (A.indicator (fun _ ↦ c)) volume 0 H := by
  have hi : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 H := intervalIntegrable_const
  exact ⟨hi.1.indicator hm,hi.2.indicator hm⟩

/-- The integral of one bout wholly in the observation is its duration. -/
theorem bout {H a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) (z : ℝ) :
    (∫ t in (0:ℝ)..H, (Ioc a b).indicator (fun _ ↦ z) t) = (b-a)*z := by
  rw [intervalIntegral.integral_of_le (ha.trans (hab.trans hb)),
    integral_indicator_const z measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc]
  have hsub : Ioc a b ⊆ Ioc 0 H := Ioc_subset_Ioc ha hb
  rw [inter_eq_left.mpr hsub, Real.volume_real_Ioc_of_le hab, smul_eq_mul]

/-- Finite bout integration is the displayed VI6.5 duration sum. -/
theorem bouts {M : ℕ} {H : ℝ} (a b z : Fin M → ℝ)
    (ha : ∀ m, 0 ≤ a m) (hab : ∀ m, a m ≤ b m) (hb : ∀ m, b m ≤ H) :
    fraction H (fun t ↦ ∑ m, (Ioc (a m) (b m)).indicator (fun _ ↦ z m) t) =
      (∑ m, (b m-a m)*z m) / H := by
  unfold fraction
  rw [intervalIntegral.integral_finsetSum (fun m _ ↦ indicator_integrable H (z m) measurableSet_Ioc)]
  simp only [bout (ha _) (hab _) (hb _)]

/-- Transition windows have total length at most twice the sum of their
radii plus the separately charged stream-disagreement duration. -/
theorem bad_duration {M : ℕ} (center radius : Fin M → ℝ)
    (hr : ∀ m, 0 ≤ radius m) (stream : Set ℝ) {dstream : ℝ}
    (stream_duration : volume.real stream ≤ dstream) :
    volume.real ((⋃ m, Icc (center m-radius m) (center m+radius m)) ∪ stream) ≤
      2 * (∑ m, radius m) + dstream := by
  have hw : ∀ m, volume.real (Icc (center m-radius m) (center m+radius m)) = 2*radius m := by
    intro m
    rw [Real.volume_real_Icc_of_le (by linarith [hr m])]
    ring
  calc
    _ ≤ volume.real (⋃ m, Icc (center m-radius m) (center m+radius m)) +
        volume.real stream := measureReal_union_le _ _
    _ ≤ (∑ m, volume.real (Icc (center m-radius m) (center m+radius m))) + dstream :=
      add_le_add (measureReal_iUnion_fintype_le _) stream_duration
    _ = _ := by simp only [hw, Finset.mul_sum]

/-- Indicator disagreement is supported in the transition/stream set.
Its integral, rather than a first choice, controls time allocation. -/
theorem time_error {H : ℝ} (hH : 0 < H) (actual reference : ℝ → ℝ)
    (ha : IntervalIntegrable actual volume 0 H)
    (hr : IntervalIntegrable reference volume 0 H)
    (arange : ∀ t ∈ Icc 0 H, actual t ∈ Icc 0 1)
    (rrange : ∀ t ∈ Icc 0 H, reference t ∈ Icc 0 1)
    (bad : Set ℝ) (hm : MeasurableSet bad) {D : ℝ}
    (duration : volume.real (bad ∩ Ioc 0 H) ≤ D)
    (agree : ∀ t ∈ Ioc 0 H, t ∉ bad → actual t = reference t) :
    |fraction H actual - fraction H reference| ≤ D/H := by
  have hb := indicator_integrable H 1 hm
  have hint : (∫ t in (0:ℝ)..H, bad.indicator (fun _ ↦ (1:ℝ)) t) =
      volume.real (bad ∩ Ioc 0 H) := by
    rw [intervalIntegral.integral_of_le hH.le, integral_indicator_const 1 hm,
      measureReal_restrict_apply hm, smul_eq_mul, mul_one]
  have h := intervalIntegral.norm_integral_le_of_norm_le hH.le
    (Filter.Eventually.of_forall fun t ht ↦ show ‖actual t-reference t‖ ≤
      bad.indicator (fun _ ↦ (1:ℝ)) t from by
      by_cases hbad : t ∈ bad
      · rw [Set.indicator_of_mem hbad, Real.norm_eq_abs, abs_le]
        have ha' := arange t ⟨ht.1.le,ht.2⟩
        have hr' := rrange t ⟨ht.1.le,ht.2⟩
        constructor <;> linarith [ha'.1,ha'.2,hr'.1,hr'.2]
      · rw [agree t ht hbad, sub_self, norm_zero, Set.indicator_of_notMem hbad]) hb
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub ha hr, hint] at h
  unfold fraction
  rw [← sub_div, abs_div, abs_of_pos hH]
  exact div_le_div_of_nonneg_right (h.trans duration) hH.le

theorem fraction_range {H : ℝ} (hH : 0 < H) (indicator : ℝ → ℝ)
    (hi : IntervalIntegrable indicator volume 0 H)
    (range : ∀ t ∈ Icc 0 H, indicator t ∈ Icc 0 1) : fraction H indicator ∈ Icc 0 1 := by
  have hl := intervalIntegral.integral_mono_on hH.le
    (f := fun _ ↦ (0:ℝ)) intervalIntegrable_const hi (fun t ht ↦ (range t ht).1)
  have hu := intervalIntegral.integral_mono_on hH.le
    (g := fun _ ↦ (1:ℝ)) hi intervalIntegrable_const (fun t ht ↦ (range t ht).2)
  simp only [intervalIntegral.integral_zero, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one] at hl hu
  exact ⟨div_nonneg hl hH.le,(div_le_one hH).mpr hu⟩

/-- A bounded occupation fraction pays its time error plus its failure
mass in expectation. This retains the sharp additive VI6.6 bill. -/
theorem mean_error {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω)
    [IsProbabilityMeasure mu] (good : Set Ω) (hm : MeasurableSet good)
    (actual reference : Ω → ℝ) (ha : Integrable actual mu) (hr : Integrable reference mu)
    (arange : ∀ z, actual z ∈ Icc 0 1) (rrange : ∀ z, reference z ∈ Icc 0 1)
    {E eps : ℝ} (hE : 0 ≤ E) (failure : mu.real goodᶜ ≤ eps)
    (distance : ∀ z ∈ good, |actual z-reference z| ≤ E) :
    |(∫ z, actual z ∂mu)-(∫ z, reference z ∂mu)| ≤ E + eps := by
  let bound := good.indicator (fun _ ↦ E) + goodᶜ.indicator (fun _ ↦ (1:ℝ))
  have hi : Integrable bound mu :=
    ((integrable_const E).indicator hm).add ((integrable_const 1).indicator hm.compl)
  have h := MeasureTheory.norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall
    fun z ↦ show ‖actual z-reference z‖ ≤ bound z from by
      by_cases hz : z ∈ good
      · simpa [bound,hz,Real.norm_eq_abs] using distance z hz
      · have h1 := arange z
        have h2 := rrange z
        simp only [bound,Pi.add_apply,Set.indicator_of_notMem hz,
          Set.indicator_of_mem (mem_compl hz),zero_add,Real.norm_eq_abs,abs_le]
        constructor <;> linarith [h1.1,h1.2,h2.1,h2.2])
  rw [integral_sub ha hr,Real.norm_eq_abs] at h
  have he : (∫ z, bound z ∂mu) = mu.real good * E + mu.real goodᶜ := by
    dsimp only [bound,Pi.add_apply]
    rw [integral_add ((integrable_const E).indicator hm)
      ((integrable_const 1).indicator hm.compl),integral_indicator_const E hm,
      integral_indicator_const 1 hm.compl]
    simp only [smul_eq_mul,mul_one]
  rw [he] at h
  have hg := mul_le_mul_of_nonneg_right (measureReal_le_one (μ := mu) (s := good)) hE
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The time observable reads the original whole native action record. -/
def nativeFraction (C : StateLearning Ω N n T Λ J) (H : ℝ)
    (marker : Ω → (ℕ → ActionSlot (Fin N)) → ℝ → ℝ) (z : Ω) : ℝ :=
  fraction H (marker z (fun k ↦ C.run.record k z))

/-- Native repeated acts and the conditional context map imply the time
bound. A context hypothesis concerns every candidate record meeting the
source windows; no native record or occupation fraction is supplied. -/
theorem native_time (C : StateLearning Ω N n T Λ J) (hC : C.Contained)
    (hu : C.control.εu = 0) {K : ℕ} {H dstream epsstream : ℝ} (hH : 0 < H)
    (label : Ω → Fin K → Fin N) (center : Ω → Fin K → ℝ) (radius : Fin K → ℝ)
    (hradius : ∀ q, 0 ≤ radius q)
    (w : ∀ z ∈ C.run.good, ∀ q, LearningWindowMargins C.run z (label z q)
      (center z q-radius q) (center z q+radius q))
    (initial : ∀ z (hz : z ∈ C.run.good) (h : 0 < K), (w z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ z (hz : z ∈ C.run.good) (q : Fin K) (h : q.val+1 < K),
      (w z hz ⟨q.val+1,h⟩).phase ≤ center z q-radius q+C.run.data.pause false ∧
      center z q+radius q+C.run.data.pause false ≤ center z ⟨q.val+1,h⟩+radius ⟨q.val+1,h⟩)
    (world : Set Ω) (hworld : MeasurableSet world)
    (world_mass : 1-epsstream ≤ C.run.data.μ.real world)
    (stream : Ω → Set ℝ) (stream_measurable : ∀ z, MeasurableSet (stream z))
    (stream_finite : ∀ z, volume (stream z) ≠ ⊤)
    (stream_duration : ∀ z, volume.real (stream z) ≤ dstream)
    (marker : Ω → (ℕ → ActionSlot (Fin N)) → ℝ → ℝ) (reference : Ω → ℝ → ℝ)
    (actual_integrable : ∀ z, IntervalIntegrable (marker z (fun k ↦ C.run.record k z)) volume 0 H)
    (reference_integrable : ∀ z, IntervalIntegrable (reference z) volume 0 H)
    (actual_range : ∀ z hist t, t ∈ Icc 0 H → marker z hist t ∈ Icc 0 1)
    (reference_range : ∀ z t, t ∈ Icc 0 H → reference z t ∈ Icc 0 1)
    (context_map : ∀ z ∈ world, ∀ hist : ℕ → ActionSlot (Fin N),
      (∀ q, (hist q.val).2 = Sum.inl (label z q) ∧
        (hist q.val).1 ∈ Icc (center z q-radius q) (center z q+radius q)) →
      ∀ t ∈ Ioc 0 H,
        t ∉ ((⋃ q, Icc (center z q-radius q) (center z q+radius q)) ∪ stream z) →
        marker z hist t = reference z t) :
    let good := C.run.good ∩ world
    MeasurableSet good ∧
    1-C.run.control.failure-epsstream ≤ C.run.data.μ.real good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ good → C.experiment.OnOwnNoise z C.horizon) ∧
    ∀ z ∈ good,
      (∀ q, (C.run.record q.val z).2 = Sum.inl (label z q) ∧
        (C.run.record q.val z).1 ∈ Icc (center z q-radius q) (center z q+radius q)) ∧
      |nativeFraction C H marker z - fraction H (reference z)| ≤
        (2 * (∑ q, radius q) + dstream)/H := by
  classical
  intro good
  obtain ⟨hm,hp,ho,_⟩ := C.own_tube hC hu
  have margins := Concepts.consecutivePlan_margins C.run label
    (fun z q ↦ center z q-radius q) (fun z q ↦ center z q+radius q) w initial next
  refine ⟨hm.inter hworld,?_,?_,?_⟩
  · have h := measureReal_union_add_inter (μ := C.run.data.μ) (s := C.run.good) hworld
    have hb := measureReal_le_one (μ := C.run.data.μ) (s := C.run.good ∪ world)
    linarith
  · filter_upwards [ho] with z hz hzg
    exact hz hzg.1
  · intro z hz
    have record_windows : ∀ q, (C.run.record q.val z).2 = Sum.inl (label z q) ∧
        (C.run.record q.val z).1 ∈ Icc (center z q-radius q) (center z q+radius q) := by
      intro q
      obtain ⟨mq,hq⟩ := margins z hz.1 q
      exact learningRun_window_at C.run z hz.1 q.val (label z q) mq hq
    refine ⟨record_windows,?_⟩
    let bad := (⋃ q, Icc (center z q-radius q) (center z q+radius q)) ∪ stream z
    have hbad : MeasurableSet bad := (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).union
      (stream_measurable z)
    have hwfinite : volume (⋃ q, Icc (center z q-radius q) (center z q+radius q)) < ⊤ := by
      simpa using (measure_biUnion_lt_top (μ := volume)
        (f := fun q ↦ Icc (center z q-radius q) (center z q+radius q))
        (s := Set.univ) Set.finite_univ (fun q _ ↦ by
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_lt_top))
    have hfinite : volume bad ≠ ⊤ :=
      (measure_union_lt_top hwfinite (stream_finite z).lt_top).ne
    have duration : volume.real (bad ∩ Ioc 0 H) ≤ 2 * (∑ q, radius q) + dstream :=
      (measureReal_mono inter_subset_left hfinite).trans
        (bad_duration (center z) radius hradius (stream z) (stream_duration z))
    exact time_error hH _ _ (actual_integrable z) (reference_integrable z)
      (actual_range z _) (reference_range z) bad hbad duration
      (context_map z hz.2 _ record_windows)

end MarkerOccupation
end
end MindFormal
