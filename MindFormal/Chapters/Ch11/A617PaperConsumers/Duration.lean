import MindFormal.Tools.A617PaperConsumers.Duration
import MindFormal.Chapters.Ch11.A617PaperConsumers.Writers

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem native_duration_lower (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {H J L b : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ J) (hz : G.W 0 i j = 0)
    (hμ : ∀ s ∈ Icc 0 H, 0 ≤ nativeWriterLoss G i j s ∧ nativeWriterLoss G i j s ≤ L)
    (hF : ∀ s ∈ Icc 0 H, J ≤ nativeWriterForcing G i j s)
    (hb : ∀ s ∈ Icc 0 H, |G.driver s.toNNReal (.inl (i, j))| ≤ b) :
    acquisitionBill J L H - 2 * b ≤ G.W H i j := by
  have hf := acquisition_forcing_lower hH hJ (nativeWriterLoss_integrable G i j hH)
    (nativeWriterForcing_integrable G i j hH) hμ hF
  have hn := nonnegative_loss_noise hH (nativeWriterLoss_integrable G i j hH)
    (fun s hs ↦ (hμ s hs).1) (by fun_prop) hb
  rw [nativeWriter_kernel G i j hH, hz, mul_zero, zero_add]
  have hh := (abs_le.mp hn).1
  linarith

theorem native_duration_upper (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {H J L b : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ J) (hz : G.W 0 i j = 0)
    (hμ : ∀ s ∈ Icc 0 H, 0 ≤ nativeWriterLoss G i j s ∧ nativeWriterLoss G i j s ≤ L)
    (hF : ∀ s ∈ Icc 0 H, nativeWriterForcing G i j s ≤ -J)
    (hb : ∀ s ∈ Icc 0 H, |G.driver s.toNNReal (.inl (i, j))| ≤ b) :
    G.W H i j ≤ -acquisitionBill J L H + 2 * b := by
  have hf := acquisition_forcing_lower hH hJ (nativeWriterLoss_integrable G i j hH)
    (nativeWriterForcing_integrable G i j hH).neg hμ
      (fun s hs ↦ by change J ≤ -nativeWriterForcing G i j s; linarith [hF s hs])
  simp only [Pi.neg_apply, mul_neg, intervalIntegral.integral_neg] at hf
  have hn := nonnegative_loss_noise hH (nativeWriterLoss_integrable G i j hH)
    (fun s hs ↦ (hμ s hs).1) (by fun_prop) hb
  rw [nativeWriter_kernel G i j hH, hz, mul_zero, zero_add]
  have hh := (abs_le.mp hn).2
  linarith

/-- 25.2.5 (CO1.6). P: any complete actual native path and finite aperture.
H: zero initial link, positive forcing floor J, full actual loss in [0,L],
and a bound b on the cumulative original relation innovation throughout the
complete stopped enclosure. C: the printed lower bound and sufficient strict
duration, its symmetric negative-write upper bound, and the L=0 JH cases.
All integrability is derived from the actual full writer; the two writers,
gain, every predictor, input and native focus/value history remain present.
This is a conditional stopped acquisition bound, not a count formula, free
enclosure or a future-dependent stochastic-kernel argument. -/
@[clause "25.2" 5]
theorem result_25_2_5_L622 (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    (H J L b : ℝ) (hH : 0 ≤ H) (hJ : 0 < J)
    (hz : G.W 0 i j = 0)
    (hμ : ∀ s ∈ Icc 0 H, 0 ≤ nativeWriterLoss G i j s ∧ nativeWriterLoss G i j s ≤ L)
    (hb : ∀ s ∈ Icc 0 H, |G.driver s.toNNReal (.inl (i, j))| ≤ b) :
    ((∀ s ∈ Icc 0 H, J ≤ nativeWriterForcing G i j s) →
      acquisitionBill J L H - 2 * b ≤ G.W H i j ∧
      (L = 0 → J * H - 2 * b ≤ G.W H i j) ∧
      (∀ w : ℝ, 0 < L → L * (w + 2 * b) < J →
        Real.log (J / (J - L * (w + 2 * b))) / L < H → w < G.W H i j)) ∧
    ((∀ s ∈ Icc 0 H, nativeWriterForcing G i j s ≤ -J) →
      G.W H i j ≤ -acquisitionBill J L H + 2 * b ∧
      (L = 0 → G.W H i j ≤ -J * H + 2 * b) ∧
      (∀ w : ℝ, 0 < L → L * (w + 2 * b) < J →
        Real.log (J / (J - L * (w + 2 * b))) / L < H → G.W H i j < -w)) := by
  constructor
  · intro hf
    have hl := native_duration_lower G i j hH hJ.le hz hμ hf hb
    refine ⟨hl, ?_, fun w hL hgap ht ↦ (duration_strict hJ hL hgap ht).trans_le hl⟩
    intro hzero
    simpa only [acquisitionBill, hzero, ite_true] using hl
  · intro hf
    have hu := native_duration_upper G i j hH hJ.le hz hμ hf hb
    refine ⟨hu, ?_, ?_⟩
    · intro hzero
      simpa only [acquisitionBill, hzero, ite_true, neg_mul] using hu
    · intro w hL hgap ht
      have hd := duration_strict hJ hL hgap ht
      linarith

end
end MindFormal.A617PaperConsumers
