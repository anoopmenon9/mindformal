import MindFormal.Tools.A695LearningValue.Marks

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory A641Practice
open scoped unitInterval ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*}

/-- A prefix count changes by exactly the next mark indicator. -/
theorem mark_count_succ (X : Ω → Set ℕ) (K : ℕ) (ω : Ω) :
    lessonCount X (K + 1) ω = lessonCount X K ω + if K ∈ X ω then 1 else 0 := by
  have he : X ω ∩ Iio (K + 1) =
      if K ∈ X ω then insert K (X ω ∩ Iio K) else X ω ∩ Iio K := by
    ext j
    by_cases hj : j = K
    · subst j
      by_cases hm : K ∈ X ω <;> simp [hm]
    · have hlt : j < K + 1 ↔ j < K := by omega
      by_cases hm : K ∈ X ω <;> simp [hm, hj, hlt]
  unfold lessonCount
  rw [he]
  by_cases hm : K ∈ X ω
  · simp only [hm, ite_true]
    exact ncard_insert_of_notMem (by simp) ((finite_Iio K).subset inter_subset_right)
  · simp only [hm, ite_false, add_zero]

theorem mark_count_le (X : Ω → Set ℕ) (K : ℕ) (ω : Ω) : lessonCount X K ω ≤ K := by
  simpa only [lessonCount, ncard_Iio_nat] using
    (ncard_le_ncard (inter_subset_right (s := X ω) (t := Iio K)) (finite_Iio K))

/-- The tail-count hitting index tests precisely the received prefix. -/
theorem mark_wait_le (X : Ω → Set ℕ) (m K : ℕ) (ω : Ω) :
    BernoulliSlots.waitingSlots (X := X) m ω ≤ (K : ℝ≥0∞) ↔ m ≤ lessonCount X K ω := by
  constructor
  · intro hw
    by_contra hn
    have hn : lessonCount X K ω < m := Nat.lt_of_not_ge hn
    have he (n : ℕ) (h : n ∈ Finset.range (K + 1)) :
        (if lessonCount X n ω < m then (1 : ℝ≥0∞) else 0) = 1 := by
      have := (lesson_count_mono X ω (Nat.le_of_lt_succ (Finset.mem_range.mp h))).trans_lt hn
      simp only [this, ite_true]
    have hl := ENNReal.sum_le_tsum (f := fun n ↦
      if lessonCount X n ω < m then (1 : ℝ≥0∞) else 0) (Finset.range (K + 1))
    rw [Finset.sum_congr rfl he] at hl
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hl
    have hlt : (K : ℝ≥0∞) < ((K + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self K
    exact (not_le_of_gt hlt) (hl.trans hw)
  · intro hh
    unfold BernoulliSlots.waitingSlots
    rw [tsum_eq_sum (s := Finset.range K) (fun n hn ↦ by
      have hK : K ≤ n := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)
      have hc := hh.trans (lesson_count_mono X ω hK)
      simp only [not_lt.mpr hc, ite_false])]
    calc
      _ ≤ ∑ _n ∈ Finset.range K, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
      _ = _ := by simp

theorem mark_wait_eq_succ (X : Ω → Set ℕ) {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (ω : Ω) :
    BernoulliSlots.waitingSlots (X := X) m ω = ((K + 1 : ℕ) : ℝ≥0∞) ↔
      lessonCount X K ω = m - 1 ∧ K ∈ X ω := by
  constructor
  · intro hw
    have hh := (mark_wait_le X m (K + 1) ω).mp hw.le
    have hn : lessonCount X K ω < m := by
      by_contra hn
      have hl := (mark_wait_le X m K ω).mpr (Nat.le_of_not_gt hn)
      rw [hw] at hl
      exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self K :
        (K : ℝ≥0∞) < ((K + 1 : ℕ) : ℝ≥0∞))) hl
    rw [mark_count_succ] at hh
    by_cases hx : K ∈ X ω
    · simp only [hx, ite_true] at hh
      exact ⟨by omega, hx⟩
    · simp only [hx, ite_false, add_zero] at hh
      omega
  · rintro ⟨hc, hx⟩
    apply BernoulliSlots.waitingSlots_first
    · rw [mark_count_succ, hc, ite_eq_left hx]
      omega
    · intro n hn
      have hmono := lesson_count_mono X ω (Nat.le_of_lt_succ hn)
      change lessonCount X n ω ≤ lessonCount X K ω at hmono
      omega

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {mark : ℕ → Set Ω} {p : I}
  (h : ConditionalMarks (μ := μ) ℱ mark p)

namespace ConditionalMarks
include h

omit [IsProbabilityMeasure μ] in
theorem count_past (K : ℕ) : Measurable[ℱ K] (lessonCount (stream (mark := mark)) K) := by
  have ha : ∀ j, j < K → MeasurableSet[ℱ K] (mark j) :=
    fun j hj ↦ ℱ.mono (Nat.succ_le_of_lt hj) _ (h.adapted j)
  let : MeasurableSpace Ω := ℱ K
  apply measurable_ncard.comp
  apply measurable_pi_iff.mpr
  intro j
  change Measurable[ℱ K] (fun ω ↦ ω ∈ mark j ∧ j < K)
  by_cases hj : j < K
  · simp only [hj, and_true]
    apply measurable_to_prop
    simpa only [preimage_singleton_true, ofPred_mem_eq] using
      (ha j hj)
  · simp only [hj, and_false]
    exact measurable_const

/-- CC9.8's negative-binomial mass, derived from the conditional mark law. -/
theorem wait_mass {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (hK : m ≤ K) :
    μ.real {ω | BernoulliSlots.waitingSlots (X := stream (mark := mark)) m ω = (K : ℝ≥0∞)} =
      ((K - 1).choose (m - 1) : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (K - m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have he : {ω | BernoulliSlots.waitingSlots (X := stream (mark := mark)) m ω = ((n + 1 : ℕ) : ℝ≥0∞)} =
      {ω | lessonCount (stream (mark := mark)) n ω = m - 1} ∩ mark n := by
    ext ω
    exact mark_wait_eq_succ _ hm n ω
  have hmeas : MeasurableSet[ℱ n] {ω | lessonCount (stream (mark := mark)) n ω = m - 1} := by
    convert (h.count_past n) (measurableSet_singleton (m - 1)) using 1
    ext ω
    simp
  rw [he, measureReal_def, h.chance n _ hmeas,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal p.property.1, ← measureReal_def,
    (h.slots.count_law n).measureReal_eq (p := fun d ↦ d = m - 1) (by measurability),
    show {d : ℕ | d = m - 1} = {m - 1} from rfl, binomial_real_singleton]
  have hm' : m - 1 + 1 = m := by omega
  have hk' : n - (m - 1) = n + 1 - m := by omega
  have hpw : (p : ℝ) ^ m = (p : ℝ) ^ (m - 1) * (p : ℝ) := by rw [← pow_succ, hm']
  simp only [Nat.succ_sub_one, hk']
  rw [hpw]
  ring

theorem wait_cdf (m K : ℕ) :
    μ.real {ω | BernoulliSlots.waitingSlots (X := stream (mark := mark)) m ω ≤ (K : ℝ≥0∞)} =
      ∑ d ∈ Finset.Icc m K, (K.choose d : ℝ) * (p : ℝ) ^ d * (1 - (p : ℝ)) ^ (K - d) := by
  have he : {ω | BernoulliSlots.waitingSlots (X := stream (mark := mark)) m ω ≤ (K : ℝ≥0∞)} =
      ⋃ d ∈ Finset.Icc m K, {ω | lessonCount (stream (mark := mark)) K ω = d} := by
    ext ω
    simp only [mark_wait_le, mem_iUnion, Finset.mem_Icc, mem_ofPred_eq]
    constructor
    · intro hm
      exact ⟨_, ⟨hm, mark_count_le _ _ _⟩, rfl⟩
    · rintro ⟨d, ⟨hm, _⟩, hd⟩
      simpa only [hd] using hm
  rw [he, measureReal_biUnion_finset (f := fun d ↦ {ω | lessonCount (stream (mark := mark)) K ω = d})
    (by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro ω hi hj
      exact hij (hi.symm.trans hj))
    (fun d _ ↦ by
      convert (h.slots.count_measurable K) (measurableSet_singleton d) using 1
      ext ω
      simp)]
  apply Finset.sum_congr rfl
  intro d _
  exact (h.slots.count_law K).measureReal_eq (p := fun n ↦ n = d) (by measurability) |>.trans
    (binomial_real_singleton K d p)

theorem wait_zero {m : ℕ} (hm : 1 ≤ m) (hp : (p : ℝ) = 0) :
    ∀ᵐ ω ∂μ, BernoulliSlots.waitingSlots (X := stream (mark := mark)) m ω = ∞ := by
  have hm0 (n : ℕ) : ∀ᵐ ω ∂μ, ω ∉ mark n := by
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq, h.mass, hp, ENNReal.ofReal_zero]
  filter_upwards [ae_all_iff.mpr hm0] with ω hw
  have hs : stream (mark := mark) ω = ∅ := by ext n; exact iff_false_intro (hw n)
  simp only [BernoulliSlots.waitingSlots, lessonCount, hs, empty_inter, ncard_empty,
    Nat.lt_of_lt_of_le Nat.zero_lt_one hm, ite_true]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem wait_one (m : ℕ) (hp : (p : ℝ) = 1) :
    ∀ᵐ ω ∂μ, BernoulliSlots.waitingSlots (X := stream (mark := mark)) m ω = (m : ℝ≥0∞) := by
  have hm1 (n : ℕ) : ∀ᵐ ω ∂μ, ω ∈ mark n := by
    rw [ae_iff]
    have hc := measure_compl (h.measurable n) (by finiteness) (μ := μ)
    have hc0 : μ (mark n)ᶜ = 0 := by
      simpa only [h.mass, hp, ENNReal.ofReal_one, measure_univ, tsub_self] using hc
    convert hc0 using 1
  filter_upwards [ae_all_iff.mpr hm1] with ω hw
  have hc (n : ℕ) : lessonCount (stream (mark := mark)) n ω = n := by
    have hs : stream (mark := mark) ω = univ := by ext n; exact iff_true_intro (hw n)
    simp only [lessonCount, hs, univ_inter, ncard_Iio_nat]
  apply BernoulliSlots.waitingSlots_first
  · rw [hc]
  · intro n hn
    simpa only [hc] using hn

end ConditionalMarks
end
end MindFormal.A695LearningValue
