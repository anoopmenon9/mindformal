import MindFormal.Run.CompanionNoisePilot.OneMark
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory

variable {G : PhysicalGlobalData 1 2 Unit Unit} {a m γ : ℝ}

theorem OneSetup.write_loss_bound (P : OneSetup G a m γ) (hG : OneTube G) :
    ∀ t ∈ Icc (0 : ℝ) 2,
      0 ≤ oneWriteLoss G m t ∧ oneWriteLoss G m t ≤ m * (301 / 500) * (801 / 1000) := by
  intro t ht
  have hb := one_damping_bounds ht ((P.filters hG).1 t ht) ((P.filters hG).2 t ht)
  have hx := hb.1.le
  have hr := hb.2.1.le
  have hxU := hb.2.2.1
  have hrU := hb.2.2.2.1
  have hm := P.m_pos.le
  unfold oneWriteLoss
  refine ⟨by positivity, ?_⟩
  have hp := mul_le_mul hxU (show mindTrace (G.state t) 0 () + 1 ≤ 801 / 500 by linarith)
    (show 0 ≤ mindTrace (G.state t) 0 () + 1 by linarith) (by norm_num : (0 : ℝ) ≤ 301 / 500)
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ m / 2 by positivity)
  nlinarith

/-- The actual trace and the complete II propagation kernel imply the
printed quantitative lower bound (17), one time unit after focus ends. -/
theorem OneSetup.mark_dose_lower (P : OneSetup G a m γ) (hG : OneTube G) :
    oneMarkFloor a m ≤ m * a / 2 * ∫ s in (0 : ℝ)..1,
      mindTrace (G.state s) 0 () * doseKernel (oneWriteLoss G m) 2 s := by
  let M := m * (301 / 500) * (801 / 1000)
  let rmin := 6 / (5 * Real.exp 1) - 1 / 500
  have hM : 0 ≤ M := by dsimp [M]; have := P.m_pos; positivity
  have hμ := oneWriteLoss_continuous G m
  have hk : ContinuousOn (doseKernel (oneWriteLoss G m) 2) (Icc (0 : ℝ) 1) := by
    apply (doseKernel_continuousOn (hμ.intervalIntegrable 0 2)).mono
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have hrc : Continuous (fun s ↦ mindTrace (G.state s) 0 ()) := by
    unfold mindTrace
    fun_prop
  have hri : IntervalIntegrable
      (fun s ↦ mindTrace (G.state s) 0 () * doseKernel (oneWriteLoss G m) 2 s) volume 0 1 :=
    (hrc.continuousOn.mul hk).intervalIntegrable_of_Icc (by norm_num)
  have hi : rmin * Real.exp (-2 * M) ≤ ∫ s in (0 : ℝ)..1,
      mindTrace (G.state s) 0 () * doseKernel (oneWriteLoss G m) 2 s := by
    calc
      _ = ∫ _s in (0 : ℝ)..1, rmin * Real.exp (-2 * M) := by simp
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hri
        intro s hs
        have hs2 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans (by norm_num)⟩
        have hr : rmin ≤ mindTrace (G.state s) 0 () := by
          have he := (abs_le.mp ((P.filters hG).2 s hs2)).1
          have hl := one_reference_trace_lower hs
          dsimp [rmin]
          linarith
        have hkL := kernel_lower_two hμ hM hs2 (fun t ht ↦ (P.write_loss_bound hG t ht).2)
        exact mul_le_mul hr hkL (Real.exp_pos _).le ((G.realPath s).property.2 0 ())
  have hma : 0 ≤ m * a / 2 := by have := P.m_pos; have := P.a_pos; positivity
  have hh := mul_le_mul_of_nonneg_left hi hma
  unfold oneMarkFloor
  have he : Real.exp (-2 * m * (301 / 500) * (801 / 1000)) = Real.exp (-2 * M) := by
    congr 1
    dsimp [M]
    ring
  rw [he]
  dsimp [rmin] at hh
  nlinarith

end
end MindFormal.CompanionNoisePilot
