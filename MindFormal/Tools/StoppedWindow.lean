import MindFormal.Tools.StoppedExponential
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Predictable event windows for the existing common-filtration integral. -/

namespace MindFormal
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-- Stopping preserves equality of two paths on a single draw, without
requiring that equality on any other draw. -/
theorem stoppedProcess_congr_path {Ω : Type*} {M N : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (he : ∀ t, M t ω = N t ω) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    stoppedProcess M τ t ω = stoppedProcess N τ t ω :=
  he ((min (t : WithTop ℝ≥0) (τ ω)).untopA)

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

/-- Both excursion signs share one history-event budget. -/
theorem itoVecCont_exp_bound_abs_on_event (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {T H : ℝ≥0} (hH : H ≤ T) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {A : Set Ω} (hA : MeasurableSet A)
    (hoff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      ∀ j, f j (s, ω) = 0) {a V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    μ.real {ω | ω ∈ A ∧ (∃ t ≤ H, a ≤ |itoVecCont B T f t ω|) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} ≤
      2 * Real.exp (-a ^ 2 / (2 * V)) * μ.real A := by
  have hpos := itoVecCont_exp_bound_on_event hB hnull hH f hA hoff (σ := 1) (by simp) ha hV
  have hneg := itoVecCont_exp_bound_on_event hB hnull hH f hA hoff (σ := -1) (by simp) ha hV
  have hsub : {ω | ω ∈ A ∧ (∃ t ≤ H, a ≤ |itoVecCont B T f t ω|) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} ⊆
      {ω | ω ∈ A ∧ (∃ t ≤ H, a ≤ 1 * itoVecCont B T f t ω) ∧
        sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} ∪
      {ω | ω ∈ A ∧ (∃ t ≤ H, a ≤ -1 * itoVecCont B T f t ω) ∧
        sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} := by
    rintro ω ⟨hA, ⟨t, ht, ha⟩, hQ⟩
    rcases le_or_gt 0 (itoVecCont B T f t ω) with h | h
    · exact Or.inl ⟨hA, ⟨t, ht, by rwa [one_mul, ← abs_of_nonneg h]⟩, hQ⟩
    · exact Or.inr ⟨hA, ⟨t, ht, by rwa [neg_one_mul, ← abs_of_neg h]⟩, hQ⟩
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hpos hneg).trans_eq (by ring)))

/-- The existing L² integrand switched on after `τ` on `A`. -/
def afterEventLoading {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) {T : ℝ≥0}
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (j : J) : Lp ℝ 2 (predMeasure ℱ μ T) :=
  f j - restrictPred (stopSet (eventStart τ A))
    (measurableSet_stopSet (isStoppingTime_eventStart hτ hA)) (f j)

omit [Fintype J] in
/-- The time representatives of the switch are the predictable event-interval
indicator, even though `A` need only be known at `τ`. -/
theorem ae_afterEventLoading_time [Countable J] {T : ℝ≥0}
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ∀ j,
      afterEventLoading hτ hA f j (s, ω) =
        if ω ∈ A ∧ τ ω < s then f j (s, ω) else 0 := by
  classical
  let S := stopSet (eventStart τ A)
  have hS := measurableSet_stopSet (isStoppingTime_eventStart hτ hA)
  let g := fun j ↦ restrictPred S hS (f j)
  have hsub : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ∀ j,
      afterEventLoading hτ hA f j (s, ω) = f j (s, ω) - g j (s, ω) := by
    apply ae_ae_of_ae_predMeasure (ℱ := ℱ) (μ := μ) (T := T)
      (P := fun z ↦ ∀ j, afterEventLoading hτ hA f j z = f j z - g j z)
    · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦
        (Lp.stronglyMeasurable (afterEventLoading hτ hA f j)).measurableSet_eq_fun
          ((Lp.stronglyMeasurable (f j)).sub (Lp.stronglyMeasurable (g j)))
    · exact ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (f j) (g j)
  filter_upwards [hsub, ae_restrictPred_time f hS] with ω hsub hcut
  filter_upwards [hsub, hcut] with s hs hc j
  rw [hs j, show g j (s, ω) = S.indicator (fun z ↦ f j z) (s, ω) from hc j]
  by_cases hω : ω ∈ A
  · by_cases ht : (s : WithTop ℝ≥0) ≤ τ ω
    · have hin : (s, ω) ∈ S := by
        simpa only [S, stopSet, Set.mem_ofPred_eq, eventStart, hω, ↓reduceIte] using ht
      rw [Set.indicator_of_mem hin, ite_eq_right (not_and_of_not_right _ (not_lt_of_ge ht)), sub_self]
    · have hout : (s, ω) ∉ S := by
        simpa only [S, stopSet, Set.mem_ofPred_eq, eventStart, hω, ↓reduceIte] using ht
      rw [Set.indicator_of_notMem hout, ite_eq_left ⟨hω, lt_of_not_ge ht⟩, sub_zero]
  · have hin : (s, ω) ∈ S := by
      change (s : WithTop ℝ≥0) ≤ eventStart τ A ω
      simp only [eventStart, hω, ↓reduceIte]
      exact le_top
    rw [Set.indicator_of_mem hin, ite_eq_right (not_and_of_not_left _ hω), sub_self]

/-- Switch off at a second stopping time; this is still an integrand of the
original common-filtration integral. -/
def eventWindowLoading {τ υ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hυ : IsStoppingTime ℱ υ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {T : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (j : J) :
    Lp ℝ 2 (predMeasure ℱ μ T) :=
  restrictPred (stopSet υ) (measurableSet_stopSet hυ) (afterEventLoading hτ hA f j)

omit [Fintype J] in
/-- Coefficients of the event window, simultaneously along almost every path. -/
theorem ae_eventWindowLoading_time [Countable J] {T : ℝ≥0}
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {τ υ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hυ : IsStoppingTime ℱ υ) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ∀ j,
      eventWindowLoading hτ hυ hA f j (s, ω) =
        if ω ∈ A ∧ τ ω < s ∧ (s : WithTop ℝ≥0) ≤ υ ω then f j (s, ω) else 0 := by
  classical
  filter_upwards [ae_afterEventLoading_time f hτ hA,
    ae_restrictPred_time (afterEventLoading hτ hA f) (measurableSet_stopSet hυ)]
    with ω hafter hcut
  filter_upwards [hafter, hcut] with s hs hc j
  change restrictPred _ _ _ (s, ω) = _
  rw [hc j]
  by_cases hυs : (s : WithTop ℝ≥0) ≤ υ ω
  · have hin : (s, ω) ∈ stopSet υ := hυs
    rw [Set.indicator_of_mem hin, hs j]
    by_cases hω : ω ∈ A <;> by_cases hτs : τ ω < (s : WithTop ℝ≥0) <;>
      simp only [hω, hτs, hυs, and_true, and_false, ↓reduceIte]
  · have hout : (s, ω) ∉ stopSet υ := hυs
    rw [Set.indicator_of_notMem hout, ite_eq_right (fun h ↦ hυs h.2.2)]

/-- The event-window integral is the indicator of the stopped increment, at
every time on one event. Both endpoint stopping properties enter as data. -/
theorem itoVecCont_eventWindow (hB : BrownianFiltration μ ℱ B)
    {T : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {τ υ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hυ : IsStoppingTime ℱ υ) (hτυ : τ ≤ υ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∀ᵐ ω ∂μ, ∀ t, itoVecCont B T (eventWindowLoading hτ hυ hA f) t ω =
      A.indicator (fun ω ↦ stoppedProcess (itoVecCont B T f) υ t ω -
        stoppedProcess (itoVecCont B T f) τ t ω) ω := by
  filter_upwards [itoVecCont_stopSet hB T (afterEventLoading hτ hA f) hυ,
    itoVecCont_afterEvent hB T f hτ hA] with ω hstop hstart t
  rw [show itoVecCont B T (eventWindowLoading hτ hυ hA f) t ω =
    stoppedProcess (itoVecCont B T (afterEventLoading hτ hA f)) υ t ω from hstop t]
  calc
    _ = stoppedProcess (fun s ω ↦ A.indicator (fun ω ↦ itoVecCont B T f s ω -
        stoppedProcess (itoVecCont B T f) τ s ω) ω) υ t ω :=
      hstart ((min (t : WithTop ℝ≥0) (υ ω)).untopA)
    _ = _ := by
      rw [stoppedProcess_indicator_comm]
      change A.indicator (fun ω ↦ stoppedProcess
        (itoVecCont B T f - stoppedProcess (itoVecCont B T f) τ) υ t ω) ω = _
      rw [stoppedProcess_sub, stoppedProcess_stoppedProcess, inf_eq_right.mpr hτυ]
      rfl

/-- Conditional exponential excursion estimate on a stopping-time window. Its
bracket condition is part of the event being priced. The future loading can
depend on the whole adapted state. -/
theorem eventWindow_exp_bound (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {T : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {τ υ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hυ : IsStoppingTime ℱ υ) (hτυ : τ ≤ υ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {a V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    μ.real {ω | ω ∈ A ∧ (∃ t ≤ T, a ≤ |stoppedProcess (itoVecCont B T f) υ t ω -
      stoppedProcess (itoVecCont B T f) τ t ω|) ∧
      sqIntegral T (fun z j ↦ eventWindowLoading hτ hυ hA f j z) ω ≤ ENNReal.ofReal V} ≤
      2 * Real.exp (-a ^ 2 / (2 * V)) * μ.real A := by
  have hoff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      ∀ j, eventWindowLoading hτ hυ hA f j (s, ω) = 0 := by
    filter_upwards [ae_eventWindowLoading_time f hτ hυ hA] with ω hω hnot
    filter_upwards [hω] with s hs j
    rw [hs j, ite_eq_right (fun h ↦ hnot h.1)]
  have hb := itoVecCont_exp_bound_abs_on_event hB hnull (le_refl T)
    (eventWindowLoading hτ hυ hA f) (hτ.measurableSpace_le _ hA) hoff ha hV
  refine le_trans ?_ hb
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [itoVecCont_eventWindow hB f hτ hυ hτυ hA] with ω hi hω
  refine ⟨hω.1, ?_, hω.2.2⟩
  obtain ⟨t, ht, ha⟩ := hω.2.1
  refine ⟨t, ht, ?_⟩
  rw [hi t, Set.indicator_of_mem hω.1]
  exact ha

omit mΩ in
/-- A loading supported on a window of length `h` spends at most `G²h` of
bracket. The row bound is needed only inside that window. -/
theorem sqIntegral_window_le_of_path {T h : ℝ≥0} (r : WithTop ℝ≥0)
    (g : ℝ≥0 × Ω → J → ℝ) (ω : Ω) (G : ℝ)
    (hg : ∀ᵐ s : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 T)),
      (r < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ r + h → ∑ j, (g (s, ω) j) ^ 2 ≤ G ^ 2) ∧
      (¬ (r < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ r + h) → ∀ j, g (s, ω) j = 0)) :
    sqIntegral T g ω ≤ ENNReal.ofReal (G ^ 2 * h) := by
  have hnorm : ∀ s, ∑ j, ‖g (s, ω) j‖ₑ ^ 2 =
      ENNReal.ofReal (∑ j, (g (s, ω) j) ^ 2) := by
    intro s
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
    congr 1
    funext j
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  induction r using WithTop.recTopCoe with
  | top =>
    have hz : sqIntegral T g ω = 0 := by
      unfold sqIntegral
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hg] with s hs
      change ∑ j, ‖g (s, ω) j‖ₑ ^ 2 = 0
      have he := hs.2 (by simp)
      simp only [he, enorm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    rw [hz]
    positivity
  | coe r =>
    have hb : sqIntegral T g ω ≤ ∫⁻ s in Ioc 0 T,
        (Ioc r (r+h)).indicator (fun _ ↦ ENNReal.ofReal (G ^ 2)) s ∂timeMeasure := by
      unfold sqIntegral
      apply lintegral_mono_ae
      filter_upwards [hg] with s hs
      by_cases hi : s ∈ Ioc r (r+h)
      · rw [Set.indicator_of_mem hi, hnorm]
        apply ENNReal.ofReal_le_ofReal
        exact hs.1 ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      · rw [Set.indicator_of_notMem hi]
        have he := hs.2 (fun ⟨h1, h2⟩ ↦ hi
          ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
        simp only [he, enorm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
          le_refl]
    refine hb.trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_)
    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const,
      MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_add, add_sub_cancel_left,
      ← ENNReal.ofReal_mul (sq_nonneg G)]

omit mΩ in
/-- A stopping time delayed by a deterministic duration is above its release. -/
theorem stoppingTime_le_add (τ : Ω → WithTop ℝ≥0) (h : ℝ≥0) :
    τ ≤ fun ω ↦ τ ω + h := by
  intro ω
  exact le_self_add

/-- The actual bracket budget on a duration window, also cut at an arbitrary
stopping time. Its only row cap is on the intersection of the two intervals. -/
theorem ae_sqIntegral_cut_eventDuration_le {T : ℝ≥0}
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {τ σ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) (h : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) (G : ℝ) :
    ∀ᵐ ω ∂μ,
      (∀ᵐ s : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 T)),
        τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω + h ∧ (s : WithTop ℝ≥0) ≤ σ ω →
          ∑ j, (f j (s, ω)) ^ 2 ≤ G ^ 2) →
      sqIntegral T (fun z j ↦ eventWindowLoading hτ (isStoppingTime_add_const hτ h) hA
        (fun j ↦ restrictPred (stopSet σ) (measurableSet_stopSet hσ) (f j)) j z) ω ≤
          ENNReal.ofReal (G ^ 2 * h) := by
  let g := fun j ↦ restrictPred (stopSet σ) (measurableSet_stopSet hσ) (f j)
  filter_upwards [ae_eventWindowLoading_time g hτ (isStoppingTime_add_const hτ h) hA,
    ae_restrictPred_time f (measurableSet_stopSet hσ)] with ω hwindow hstop hcap
  apply sqIntegral_window_le_of_path (τ ω)
  filter_upwards [hwindow, hstop, hcap] with s hw hs hc
  constructor
  · intro htime
    change (∑ j, (eventWindowLoading hτ (isStoppingTime_add_const hτ h) hA g j
      (s, ω)) ^ 2) ≤ G ^ 2
    by_cases hω : ω ∈ A
    · by_cases hσs : (s : WithTop ℝ≥0) ≤ σ ω
      · have he : ∀ j, eventWindowLoading hτ (isStoppingTime_add_const hτ h) hA g j
            (s, ω) = f j (s, ω) := by
          intro j
          rw [hw j, ite_eq_left ⟨hω, htime⟩, hs j,
            Set.indicator_of_mem (show (s, ω) ∈ stopSet σ from hσs)]
        simp only [he]
        exact hc ⟨htime.1, htime.2, hσs⟩
      · have he : ∀ j, eventWindowLoading hτ (isStoppingTime_add_const hτ h) hA g j
            (s, ω) = 0 := by
          intro j
          rw [hw j, ite_eq_left ⟨hω, htime⟩, hs j,
            Set.indicator_of_notMem (show (s, ω) ∉ stopSet σ from hσs)]
        simp only [he, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        exact sq_nonneg G
    · have he : ∀ j, eventWindowLoading hτ (isStoppingTime_add_const hτ h) hA g j
          (s, ω) = 0 := by
        intro j
        rw [hw j, ite_eq_right (fun h ↦ hω h.1)]
      simp only [he, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      exact sq_nonneg G
  · intro htime j
    rw [hw j, ite_eq_right (fun h ↦ htime h.2)]

/-- Conditional excursion bound over a duration after a stopping time. The
bracket is the actual predictable window loading, including the history gate. -/
theorem eventDuration_exp_bound (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {T : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (h : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) {a V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    μ.real {ω | ω ∈ A ∧ (∃ t ≤ T,
      a ≤ |stoppedProcess (itoVecCont B T f) (fun ω ↦ τ ω + h) t ω -
        stoppedProcess (itoVecCont B T f) τ t ω|) ∧
      sqIntegral T (fun z j ↦ eventWindowLoading hτ (isStoppingTime_add_const hτ h) hA f j z)
        ω ≤ ENNReal.ofReal V} ≤
      2 * Real.exp (-a ^ 2 / (2 * V)) * μ.real A :=
  eventWindow_exp_bound hB hnull f hτ (isStoppingTime_add_const hτ h)
    (stoppingTime_le_add τ h) hA ha hV

end ItoFiltration
end
end MindFormal
