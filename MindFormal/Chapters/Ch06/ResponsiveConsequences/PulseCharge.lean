import MindFormal.Chapters.Ch06.ResponsiveConsequences.NativeEvents
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal BigOperators

/-- Moving one half-open focus interval changes its support only between
the two starts and between the two expiries. Endpoints are included in the
enclosing set, so the assertion also holds at a native selection or expiry. -/
theorem pulse_window_support (s s' ρ t : ℝ)
    (h : t ∉ Icc (min s s') (max s s') ∪
      Icc (min (s+ρ) (s'+ρ)) (max (s+ρ) (s'+ρ))) :
    (s ≤ t ∧ t < s+ρ) ↔ (s' ≤ t ∧ t < s'+ρ) := by
  simp only [mem_union, mem_Icc, not_or, not_and_or] at h
  rcases le_total s s' with hs | hs
  · have hs' : s+ρ ≤ s'+ρ := by linarith
    rw [min_eq_left hs,max_eq_right hs,min_eq_left hs',max_eq_right hs'] at h
    constructor <;> intro ht <;> rcases h.1 with h1 | h1 <;>
      rcases h.2 with h2 | h2 <;> constructor <;> linarith
  · have hs' : s'+ρ ≤ s+ρ := by linarith
    rw [min_eq_right hs,max_eq_left hs,min_eq_right hs',max_eq_left hs'] at h
    constructor <;> intro ht <;> rcases h.1 with h1 | h1 <;>
      rcases h.2 with h2 | h2 <;> constructor <;> linarith

/-- A completed matching focus prefix has a discrepancy set priced by
twice the sum of its timestamp shifts. This is a support estimate for the
existing historyPulse, with its original half-open convention. -/
theorem history_pulse_charge {N : ℕ} (h h' : FiniteActionHistory (Fin N))
    (K : ℕ) (ρ : ℝ)
    (labels : ∀ k < K, (h.val k).2=(h'.val k).2)
    (tail : ∀ k, K ≤ k → (h.val k).2=Sum.inr () ∧ (h'.val k).2=Sum.inr ()) :
    ∃ bad : Set ℝ, MeasurableSet bad ∧ volume bad ≠ ∞ ∧
      volume.real bad ≤ 2*∑ k ∈ Finset.range K, |(h.val k).1-(h'.val k).1| ∧
      (∀ t, t ∉ bad → historyPulse ρ h t=historyPulse ρ h' t) := by
  classical
  let A := fun k : Fin K ↦ Icc (min (h.val k).1 (h'.val k).1)
    (max (h.val k).1 (h'.val k).1) ∪
      Icc (min ((h.val k).1+ρ) ((h'.val k).1+ρ))
        (max ((h.val k).1+ρ) ((h'.val k).1+ρ))
  let bad := ⋃ k, A k
  have hA : ∀ k, MeasurableSet (A k) := fun _ ↦ measurableSet_Icc.union measurableSet_Icc
  have hsize (k : Fin K) : volume.real (A k) ≤ 2*|(h.val k).1-(h'.val k).1| := by
    calc
      volume.real (A k) ≤ volume.real (Icc (min (h.val k).1 (h'.val k).1)
          (max (h.val k).1 (h'.val k).1))+
        volume.real (Icc (min ((h.val k).1+ρ) ((h'.val k).1+ρ))
          (max ((h.val k).1+ρ) ((h'.val k).1+ρ))) := measureReal_union_le _ _
      _ = 2*|(h.val k).1-(h'.val k).1| := by
        simp only [Real.volume_real_Icc, max_sub_min_eq_abs,
          add_sub_add_right_eq_sub,abs_sub_comm]
        rw [max_eq_left (abs_nonneg ((h.val k).1-(h'.val k).1))]
        ring
  have compact : IsCompact bad := isCompact_iUnion fun _ ↦ isCompact_Icc.union isCompact_Icc
  refine ⟨bad,MeasurableSet.iUnion hA,compact.measure_lt_top.ne,?_,?_⟩
  · calc
      volume.real bad ≤ ∑ k, volume.real (A k) := measureReal_iUnion_fintype_le A
      _ ≤ ∑ k : Fin K, 2*|(h.val k).1-(h'.val k).1| := Finset.sum_le_sum fun k _ ↦ hsize k
      _ = 2*∑ k ∈ Finset.range K, |(h.val k).1-(h'.val k).1| := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun k ↦ |(h.val k).1-(h'.val k).1|) K
  · intro t ht
    have windows (k : ℕ) (hk : k < K) :=
      pulse_window_support (h.val k).1 (h'.val k).1 ρ t
        (fun hm ↦ ht (mem_iUnion.mpr ⟨⟨k,hk⟩,hm⟩))
    funext i
    have he : (∃ k, (h.val k).2=Sum.inl i ∧ (h.val k).1 ≤ t ∧ t < (h.val k).1+ρ) ↔
        ∃ k, (h'.val k).2=Sum.inl i ∧ (h'.val k).1 ≤ t ∧ t < (h'.val k).1+ρ := by
      constructor
      · rintro ⟨k,hi,hw⟩
        have hk : k < K := by
          by_contra hn
          rw [(tail k (Nat.le_of_not_gt hn)).1] at hi
          cases hi
        exact ⟨k,(labels k hk) ▸ hi,(windows k hk).mp hw⟩
      · rintro ⟨k,hi,hw⟩
        have hk : k < K := by
          by_contra hn
          rw [(tail k (Nat.le_of_not_gt hn)).2] at hi
          cases hi
        exact ⟨k,(labels k hk).symm ▸ hi,(windows k hk).mpr hw⟩
    simp only [historyPulse,he]

/-- Integrating the actual full focus-vector discrepancy gives the same
two-endpoint bill. Overlapping supports, simultaneous events, zero shifts and
the physical interval's clipped endpoints require no independence or
separation assumption. -/
theorem history_pulse_integral_charge {N : ℕ} (h h' : FiniteActionHistory (Fin N))
    (K : ℕ) (ρ : ℝ)
    (labels : ∀ k < K, (h.val k).2=(h'.val k).2)
    (tail : ∀ k, K ≤ k → (h.val k).2=Sum.inr () ∧ (h'.val k).2=Sum.inr ())
    (I : Set ℝ) :
    (∫⁻ t in I, ENNReal.ofReal ‖historyPulse ρ h t-historyPulse ρ h' t‖) ≤
      ENNReal.ofReal (2*∑ k ∈ Finset.range K, |(h.val k).1-(h'.val k).1|) := by
  classical
  obtain ⟨bad,hm,hfinite,hbill,heq⟩ := history_pulse_charge h h' K ρ labels tail
  have bound (t : ℝ) : ‖historyPulse ρ h t-historyPulse ρ h' t‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    change |historyPulse ρ h t i-historyPulse ρ h' t i| ≤ 1
    unfold historyPulse
    split_ifs <;> norm_num
  calc
    (∫⁻ t in I, ENNReal.ofReal ‖historyPulse ρ h t-historyPulse ρ h' t‖) ≤
        ∫⁻ t, ENNReal.ofReal ‖historyPulse ρ h t-historyPulse ρ h' t‖ :=
      lintegral_mono' Measure.restrict_le_self (le_refl _)
    _ ≤ ∫⁻ t, bad.indicator (fun _ ↦ (1:ℝ≥0∞)) t := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ bad
      · simpa [ht] using ENNReal.ofReal_le_ofReal (bound t)
      · simp [ht,heq t ht]
    _ = volume bad := by rw [lintegral_indicator hm]; simp
    _ = ENNReal.ofReal (volume.real bad) := (ENNReal.ofReal_toReal hfinite).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbill

end
end MindFormal.ResponsiveConsequences
