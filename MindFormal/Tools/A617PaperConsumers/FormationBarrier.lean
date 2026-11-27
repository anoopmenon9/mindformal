import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Filter Topology

/-- A phase barrier ignores the two calendar endpoints in the drift bound.
The integral and the continuous path still retain both endpoint values. -/
theorem barrier_upper_open_le {t0 t1 b : ℝ} (h01 : t0 ≤ t1) (w D B M : ℝ → ℝ)
    (hw : ContinuousOn w (Icc t0 t1)) (hD : IntervalIntegrable D volume t0 t1)
    (hB : IntervalIntegrable B volume t0 t1) (hB0 : ∀ s ∈ Icc t0 t1, 0 ≤ B s)
    (hM : ∀ s ∈ Icc t0 t1, |M s| ≤ b)
    (hinc : ∀ a ∈ Icc t0 t1, (∀ s ∈ Ioc a t1, 0 < w s) →
      w t1 - w a ≤ (∫ s in a..t1, D s) + (M t1 - M a))
    (hpos : ∀ s ∈ Ioo t0 t1, 0 < w s → D s ≤ B s) (hw0 : w t0 ≤ 0) :
    w t1 ≤ (∫ s in t0..t1, B s) + 2 * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hM t0 ⟨le_rfl, h01⟩)
  have hBint : 0 ≤ ∫ s in t0..t1, B s := intervalIntegral.integral_nonneg h01 hB0
  by_cases hend : w t1 ≤ 0
  · linarith
  rw [not_le] at hend
  set S := Icc t0 t1 ∩ w ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨t0, ⟨le_rfl, h01⟩, hw0⟩
  have hSb : BddAbove S := ⟨t1, fun s hs ↦ hs.1.2⟩
  set τ := sSup S with hτ
  have hτS : τ ∈ S := hSc.csSup_mem hSne hSb
  have hτ0 : t0 ≤ τ := le_csSup hSb ⟨⟨le_rfl, h01⟩, hw0⟩
  have hτ1 : τ ≤ t1 := hτS.1.2
  have hwτ : w τ ≤ 0 := hτS.2
  have hτlt : τ < t1 := lt_of_le_of_ne hτ1 (fun he ↦ by rw [he] at hwτ; linarith)
  have hafter (s : ℝ) (hs : s ∈ Ioc τ t1) : 0 < w s := by
    rcases eq_or_lt_of_le hs.2 with he | hlt
    · rw [he]; exact hend
    · by_contra hns
      rw [not_lt] at hns
      have : s ≤ τ := le_csSup hSb ⟨⟨hτ0.trans hs.1.le, hs.2⟩, hns⟩
      linarith [hs.1]
  have hDsub : IntervalIntegrable D volume τ t1 := hD.mono_set (by
    rw [uIcc_of_le hτ1, uIcc_of_le h01]
    exact Icc_subset_Icc hτ0 le_rfl)
  have hBsub : IntervalIntegrable B volume τ t1 := hB.mono_set (by
    rw [uIcc_of_le hτ1, uIcc_of_le h01]
    exact Icc_subset_Icc hτ0 le_rfl)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hτ1 hDsub hBsub (fun s hs ↦
    hpos s ⟨hτ0.trans_lt hs.1, hs.2⟩ (hafter s ⟨hs.1, hs.2.le⟩))
  have hsplit : (∫ s in t0..t1, B s) = (∫ s in t0..τ, B s) + ∫ s in τ..t1, B s :=
    (intervalIntegral.integral_add_adjacent_intervals (hB.mono_set (by
      rw [uIcc_of_le hτ0, uIcc_of_le h01]
      exact Icc_subset_Icc le_rfl hτ1)) hBsub).symm
  have hfirst : 0 ≤ ∫ s in t0..τ, B s :=
    intervalIntegral.integral_nonneg hτ0 (fun s hs ↦ hB0 s ⟨hs.1, hs.2.trans hτ1⟩)
  have hi := hinc τ ⟨hτ0, hτ1⟩ hafter
  have hM1 := abs_le.mp (hM t1 ⟨h01, le_rfl⟩)
  have hMτ := abs_le.mp (hM τ ⟨hτ0, hτ1⟩)
  linarith [hM1.2, hMτ.1]

end
end MindFormal.A617PaperConsumers
