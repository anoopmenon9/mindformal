import MindFormal.Run.CountableContinuationRepair.SharpPath
set_option linter.style.header false

/-! A short full-state tube for the original sharp equations. Positive
activity is proved before the floor term is removed; the regulator is not
silently discarded. These bounds are independent of the example's clocks. -/
namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory
open CountableContinuationRepair
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem integral_drift_bound (G : SharpPath N n T Λ) {H K t : ℝ}
    (ht : t ∈ Icc 0 H)
    (hK : ∀ s ∈ Icc 0 H, ∀ c,
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤ K)
    (c : CoordinateIndex (Fin N) n T Λ) :
    |∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤
      K * t := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (C := K) (f := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c)
    (fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      simpa only [Real.norm_eq_abs] using hK s ⟨hs.1.le, hs.2.trans ht.2⟩ c)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] using hh

theorem sharp_activity_lower (G : SharpPath N n T Λ) {H K b t : ℝ}
    (ht : t ∈ Icc 0 H)
    (hK : ∀ s ∈ Icc 0 H, ∀ c,
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤ K)
    (hnoise : ∀ c s, s ∈ Icc 0 H → |G.driver s.toNNReal c| ≤ b) (i : Fin N) :
    mindActivity (G.state 0) i - K * t - b ≤ mindActivity (G.state t) i := by
  have hi := G.activity_increment_raw i le_rfl ht.1
  have hI := (abs_le.mp (integral_drift_bound G ht hK (.inr (.inl i)))).1
  have hn := (abs_le.mp (hnoise (.inr (.inl i)) t ht)).1
  have hp := (G.reflection_field i).2.2.1 (mem_Ici.mpr (le_refl 0))
    (mem_Ici.mpr ht.1) ht.1
  change mindActivity (G.state t) i - mindActivity (G.state 0) i =
    (∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
      (.inr (.inl i))) + _ + _ at hi
  simp only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] at hi
  linarith

theorem sharp_no_push (G : SharpPath N n T Λ) {H K b : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s ∈ Icc 0 H, ∀ c,
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤ K)
    (hnoise : ∀ c s, s ∈ Icc 0 H → |G.driver s.toNNReal c| ≤ b)
    (hstart : ∀ i, K * H + b < mindActivity (G.state 0) i)
    {t : ℝ} (ht : t ∈ Icc 0 H) (i : Fin N) : G.realPush t i = G.realPush 0 i := by
  apply ((G.reflection_field i).2.2.2 0 t le_rfl ht.1 ?_).symm
  intro s hs
  have hh := sharp_activity_lower G ⟨hs.1, hs.2.trans ht.2⟩ hK hnoise i
  have hm := mul_le_mul_of_nonneg_left (hs.2.trans ht.2) hK0
  linarith [hstart i]

theorem sharp_interior_increment (G : SharpPath N n T Λ) {H K b : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s ∈ Icc 0 H, ∀ c,
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤ K)
    (hnoise : ∀ c s, s ∈ Icc 0 H → |G.driver s.toNNReal c| ≤ b)
    (hstart : ∀ i, K * H + b < mindActivity (G.state 0) i)
    {t : ℝ} (ht : t ∈ Icc 0 H) (c : CoordinateIndex (Fin N) n T Λ) :
    G.state t c - G.state 0 c =
      (∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c) +
      G.driver t.toNNReal c := by
  rcases c with ij | (i | (ibt | il))
  · simpa only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] using
      G.increment (.inl ij) rfl le_rfl ht.1
  · have hh := G.activity_increment_raw i le_rfl ht.1
    rw [sharp_no_push G hK0 hK hnoise hstart ht i, sub_self, add_zero] at hh
    simpa only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero,
      assembledDrift, Sum.elim_inr, Sum.elim_inl, mindActivity] using hh
  · simpa only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] using
      G.increment (.inr (.inr (.inl ibt))) rfl le_rfl ht.1
  · simpa only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] using
      G.increment (.inr (.inr (.inr il))) rfl le_rfl ht.1

theorem sharp_interior_tube (G : SharpPath N n T Λ) {H K b : ℝ} (hH : 0 ≤ H)
    (hK0 : 0 ≤ K) (hb0 : 0 ≤ b)
    (hK : ∀ s ∈ Icc 0 H, ∀ c,
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤ K)
    (hnoise : ∀ c s, s ∈ Icc 0 H → |G.driver s.toNNReal c| ≤ b)
    (hstart : ∀ i, K * H + b < mindActivity (G.state 0) i)
    {t : ℝ} (ht : t ∈ Icc 0 H) : ‖G.state t - G.state 0‖ ≤ K * H + b := by
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg hK0 hH) hb0)).mpr
  intro c
  rw [Real.norm_eq_abs]
  change |G.state t c - G.state 0 c| ≤ _
  rw [sharp_interior_increment G hK0 hK hnoise hstart ht c]
  exact (abs_add_le _ _).trans ((add_le_add (integral_drift_bound G ht hK c)
    (hnoise c t ht)).trans (add_le_add (mul_le_mul_of_nonneg_left ht.2 hK0) le_rfl))

end
end MindFormal.A640ImaginedGoal
