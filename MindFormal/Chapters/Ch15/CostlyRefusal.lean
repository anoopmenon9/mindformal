import MindFormal.Chapters.Ch15.OwnershipAccounting
import MindFormal.Chapters.Ch15.DistributionRead
import MindFormal.Chapters.Ch15.HeldExposure
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- IX3's oriented acquired comparison; the coefficients are positive reads,
not negative primary deliveries. -/
def refusalValue {N : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N 2 T Λ)
    (a : T) (accept refuse : Fin N) (pay cost t : ℝ) : ℝ :=
  cost * (G.v t accept 1 a - G.v t refuse 1 a) -
    pay * (G.v t accept 0 a - G.v t refuse 0 a)

/-- IX3.1's complete two - kind drift, including the full endogenous residual. -/
def refusalDrift {N : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N 2 T Λ) (a : T) (accept refuse : Fin N)
    (pay cost t : ℝ) : ℝ :=
  (G.p t accept - G.p t refuse) *
    (cost * G.data.η 1 * G.data.response (assembledResidual G.data (G.input t) (G.state t) a) 1 -
      pay * G.data.η 0 * G.data.response (assembledResidual G.data (G.input t) (G.state t) a) 0)

/-- The signed sum of the original innovations, retaining their correlations. -/
def refusalNoise {N : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N 2 T Λ)
    (a : T) (accept refuse : Fin N) (pay cost t : ℝ) : ℝ :=
  cost * (G.driver t.toNNReal (.inr (.inr (.inl (accept,1,a)))) -
    G.driver t.toNNReal (.inr (.inr (.inl (refuse,1,a))))) -
  pay * (G.driver t.toNNReal (.inr (.inr (.inl (accept,0,a)))) -
    G.driver t.toNNReal (.inr (.inr (.inl (refuse,0,a)))))

variable {N : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem refusal_drift_integrable (G : PhysicalGlobalData N 2 T Λ)
    (a : T) (accept refuse : Fin N) (pay cost : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (refusalDrift G a accept refuse pay cost) volume s t := by
  have hp := (physicalGlobal_drift_coordinate_integrable G
    (.inr (.inr (.inl (accept,0,a)))) hs hst).sub
    (physicalGlobal_drift_coordinate_integrable G
      (.inr (.inr (.inl (refuse,0,a)))) hs hst)
  have hc := (physicalGlobal_drift_coordinate_integrable G
    (.inr (.inr (.inl (accept,1,a)))) hs hst).sub
    (physicalGlobal_drift_coordinate_integrable G
      (.inr (.inr (.inl (refuse,1,a)))) hs hst)
  convert (hc.const_mul cost).sub (hp.const_mul pay) using 1
  funext u
  simp only [valueDrift_eq]
  dsimp [refusalDrift, PhysicalGlobalData.p, PhysicalGlobalData.r]
  ring

/-- Integration of III, before any sign inference or native event transfer. -/
theorem refusal_accounting (G : PhysicalGlobalData N 2 T Λ)
    (a : T) (accept refuse : Fin N) (pay cost : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    refusalValue G a accept refuse pay cost t - refusalValue G a accept refuse pay cost s =
      (∫ u in s..t, refusalDrift G a accept refuse pay cost u) +
        (refusalNoise G a accept refuse pay cost t -
          refusalNoise G a accept refuse pay cost s) := by
  have hp := actual_pair_contrast G t (hs.trans hst) accept refuse 0 a
  have hc := actual_pair_contrast G t (hs.trans hst) accept refuse 1 a
  have hps := actual_pair_contrast G s hs accept refuse 0 a
  have hcs := actual_pair_contrast G s hs accept refuse 1 a
  have hpay := (physicalGlobal_drift_coordinate_integrable G
    (.inr (.inr (.inl (accept,0,a)))) (le_refl 0) (hs.trans hst)).sub
    (physicalGlobal_drift_coordinate_integrable G
      (.inr (.inr (.inl (refuse,0,a)))) (le_refl 0) (hs.trans hst))
  have hcost := (physicalGlobal_drift_coordinate_integrable G
    (.inr (.inr (.inl (accept,1,a)))) (le_refl 0) (hs.trans hst)).sub
    (physicalGlobal_drift_coordinate_integrable G
      (.inr (.inr (.inl (refuse,1,a)))) (le_refl 0) (hs.trans hst))
  have hp' : IntervalIntegrable (fun u ↦ (G.p u accept - G.p u refuse) * G.data.η 0 *
      G.data.response (assembledResidual G.data (G.input u) (G.state u) a) 0) volume 0 t := by
    convert hpay using 1
    funext u
    simp only [valueDrift_eq]
    dsimp [PhysicalGlobalData.p, PhysicalGlobalData.r]
    ring
  have hc' : IntervalIntegrable (fun u ↦ (G.p u accept - G.p u refuse) * G.data.η 1 *
      G.data.response (assembledResidual G.data (G.input u) (G.state u) a) 1) volume 0 t := by
    convert hcost using 1
    funext u
    simp only [valueDrift_eq]
    dsimp [PhysicalGlobalData.p, PhysicalGlobalData.r]
    ring
  have subI (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 t) :
      (∫ u in (0 : ℝ)..t, f u) - (∫ u in (0 : ℝ)..s, f u) = ∫ u in s..t, f u := by
    have hfs := hf.mono_set (by
      rw [uIcc_of_le hs, uIcc_of_le (hs.trans hst)]
      exact Icc_subset_Icc le_rfl hst)
    exact sub_eq_iff_eq_add.mpr
      ((intervalIntegral.integral_add_adjacent_intervals hfs
        (hf.mono_set (by
          rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]
          exact Icc_subset_Icc hs le_rfl))).symm.trans (add_comm _ _))
  have hr : (∫ u in s..t, refusalDrift G a accept refuse pay cost u) =
      cost * (∫ u in s..t, (G.p u accept - G.p u refuse) * G.data.η 1 *
        G.data.response (assembledResidual G.data (G.input u) (G.state u) a) 1) -
      pay * (∫ u in s..t, (G.p u accept - G.p u refuse) * G.data.η 0 *
        G.data.response (assembledResidual G.data (G.input u) (G.state u) a) 0) := by
    have subset : uIcc s t ⊆ uIcc 0 t := by
      rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]
      exact Icc_subset_Icc hs le_rfl
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hc'.mono_set subset).const_mul cost)
        ((hp'.mono_set subset).const_mul pay)]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp [refusalDrift]
    ring
  rw [hr, ← subI _ hc', ← subI _ hp']
  dsimp [refusalValue, refusalNoise] at *
  dsimp [PhysicalGlobalData.p, PhysicalGlobalData.v, PhysicalGlobalData.r] at *
  linear_combination cost * hc - pay * hp - cost * hcs + pay * hps

/-- The receipt bounds imply the signed differential writer, with no part held. -/
theorem refusal_writer_lower {C Cm Cp Km Kp ep ec pay cost dp dc : ℝ}
    (hp : 0 ≤ pay) (hc : 0 ≤ cost) (hep : 0 ≤ ep) (hec : 0 ≤ ec)
    (hCm : 0 ≤ Cm) (hKm : 0 ≤ Km) (hKp : 0 ≤ Kp)
    (hC : Cm ≤ C) (hC' : C ≤ Cp) (hcost : Km ≤ dc) (hpay : dp ≤ Kp) :
    cost * ec * Cm * Km - pay * ep * Cp * Kp ≤
      C * (cost * ec * dc - pay * ep * dp) := by
  have hC0 := hCm.trans hC
  have h1 := mul_le_mul hC hcost hKm hC0
  have h2 := mul_le_mul_of_nonneg_left hpay hC0
  have h3 := mul_le_mul_of_nonneg_right hC' hKp
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hec),
    mul_le_mul_of_nonneg_left (h2.trans h3) (mul_nonneg hp hep)]

/-- IX3.5: prior receipt, adverse presentation, activity support and innovation
allowance yield the complete refusal inequality on the actual history. -/
theorem refusal_receipt_bound (G : PhysicalGlobalData N 2 T Λ)
    (a : T) (accept refuse : Fin N) (pay cost : ℝ) {h H : ℝ}
    (hh : 0 ≤ h) (hH : h ≤ H) {Cm Cp Km Kp showLoss support noise : ℝ}
    (hp : 0 ≤ pay) (hc : 0 ≤ cost) (heta : ∀ b, 0 ≤ G.data.η b) (hCm : 0 ≤ Cm) (hKm : 0 ≤ Km)
      (hKp : 0 ≤ Kp)
    (presence : ∀ t ∈ Icc (0 : ℝ) h, Cm ≤ G.p t accept - G.p t refuse ∧
      G.p t accept - G.p t refuse ≤ Cp)
    (receipt : ∀ t ∈ Icc (0 : ℝ) h,
      Km ≤ G.data.response (assembledResidual G.data (G.input t) (G.state t) a) 1 ∧
      G.data.response (assembledResidual G.data (G.input t) (G.state t) a) 0 ≤ Kp)
    (after : -showLoss ≤ ∫ t in h..H, refusalDrift G a accept refuse pay cost t)
    (hx : G.x H accept - G.x H refuse ≤ support)
    (hn : |refusalNoise G a accept refuse pay cost H| ≤ noise) :
    refusalValue G a accept refuse pay cost 0 + h *
      (cost * G.data.η 1 * Cm * Km - pay * G.data.η 0 * Cp * Kp) -
        showLoss - support - noise ≤
      G.x H refuse - G.x H accept + refusalValue G a accept refuse pay cost H := by
  have hi := refusal_accounting G a accept refuse pay cost (le_refl 0) (hh.trans hH)
  have hi0 : refusalNoise G a accept refuse pay cost 0 = 0 := by
    simp [refusalNoise, G.driver_zero]
  rw [hi0, sub_zero] at hi
  have hl : h * (cost * G.data.η 1 * Cm * Km - pay * G.data.η 0 * Cp * Kp) ≤
      ∫ t in (0 : ℝ)..h, refusalDrift G a accept refuse pay cost t := by
    calc
      _ = ∫ _ in (0 : ℝ)..h,
          cost * G.data.η 1 * Cm * Km - pay * G.data.η 0 * Cp * Kp := by simp; ring
      _ ≤ _ := intervalIntegral.integral_mono_on hh intervalIntegrable_const
        (refusal_drift_integrable G a accept refuse pay cost (le_refl 0) hh) (fun t ht ↦
          refusal_writer_lower hp hc (heta 0) (heta 1) hCm hKm hKp
            (presence t ht).1 (presence t ht).2 (receipt t ht).1 (receipt t ht).2)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (refusal_drift_integrable G a accept refuse pay cost (le_refl 0) hh)
    (refusal_drift_integrable G a accept refuse pay cost hh hH)] at hi
  linarith [(abs_le.mp hn).1]

/-- IX3.3's computed reference contrast in the calibrated disparity corner. -/
def shareContrast (pot pay cost share : ℝ) : ℝ := cost * max (pot - 2 * share) 0 - pay * share

def refusedShareCutoff (pot pay cost : ℝ) : ℝ := cost * pot / (pay + 2 * cost)

theorem positive_refused_interval {pot pay cost : ℝ}
    (hpot : 0 < pot) (hp : 0 < pay) (hc : 0 < cost) :
    0 < refusedShareCutoff pot pay cost ∧ refusedShareCutoff pot pay cost < pot / 2 ∧
    (∀ share, 0 < share → share ≤ pot / 2 →
      (0 < shareContrast pot pay cost share ↔ share < refusedShareCutoff pot pay cost)) ∧
    shareContrast pot pay cost (pot / 2) < 0 ∧
    shareContrast pot pay cost (refusedShareCutoff pot pay cost / 2) = cost * pot / 2 := by
  have hd : 0 < pay + 2 * cost := by positivity
  have ht : 0 < refusedShareCutoff pot pay cost := div_pos (mul_pos hc hpot) hd
  have hhalf : refusedShareCutoff pot pay cost < pot / 2 := by
    unfold refusedShareCutoff
    rw [div_lt_iff₀ hd]
    nlinarith [mul_pos hp hpot]
  refine ⟨ht, hhalf, ?_, ?_, ?_⟩
  · intro share _ hs
    rw [shareContrast, max_eq_left (by linarith), refusedShareCutoff, lt_div_iff₀ hd]
    constructor <;> intro h <;> nlinarith
  · simp only [shareContrast]
    rw [max_eq_left (by linarith : 0 ≤ pot - 2 * (pot / 2))]
    nlinarith
  · unfold shareContrast
    rw [max_eq_left (by linarith : 0 ≤ pot - 2 * (refusedShareCutoff pot pay cost / 2))]
    unfold refusedShareCutoff
    field_simp
    ring

theorem cash_control_contrast {pay share : ℝ} (hp : 0 < pay) (hs : 0 < share) (pot : ℝ) :
    shareContrast pot pay 0 share = -pay * share ∧ shareContrast pot pay 0 share < 0 := by
  simp only [shareContrast, zero_mul, zero_sub]
  exact ⟨by ring, by nlinarith [mul_pos hp hs]⟩

theorem refusal_probability_decreases {pot pay cost spread : ℝ}
    (hp : 0 < pay) (hc : 0 ≤ cost) (hs : 0 < spread) :
    StrictAnti (fun share ↦ normalCDF (shareContrast pot pay cost share / spread)) := by
  intro x y hxy
  apply normalCDF_strictMono
  apply (div_lt_div_iff_of_pos_right hs).mpr
  have hm : max (pot - 2 * y) 0 ≤ max (pot - 2 * x) 0 :=
    max_le_max (by linarith) le_rfl
  dsimp [shareContrast]
  nlinarith [mul_le_mul_of_nonneg_left hm hc, mul_pos hp (sub_pos.mpr hxy)]

end
end MindFormal.Transactions
