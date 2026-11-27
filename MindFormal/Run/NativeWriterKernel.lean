import MindFormal.Run.ProjectedHistory
import MindFormal.Run.ActualWriting
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The existing scalar variation identity in its stable-kernel notation.
This only changes notation and distributes its terminal scalar factor. -/
theorem linear_variation_kernel {t W0 : ℝ} (ht : 0 ≤ t) (w ξ μ F : ℝ → ℝ)
    (hμ : IntervalIntegrable μ volume 0 t) (hF : IntervalIntegrable F volume 0 t)
    (hwc : Continuous w) (hξc : Continuous ξ)
    (hw : ∀ s ∈ Icc 0 t, w s = W0+(∫ u in (0 : ℝ)..s, F u-μ u*w u)+ξ s) :
    w t = doseRetention μ t*W0+(∫ s in (0 : ℝ)..t, doseKernel μ t s*F s)+
      (ξ t-∫ s in (0 : ℝ)..t, doseKernel μ t s*μ s*ξ s) := by
  have he := linear_variation ht w ξ μ F hμ hF hwc hξc hw
  have hinv : Real.exp (-∫ s in (0 : ℝ)..t, μ s)*
      Real.exp (∫ s in (0 : ℝ)..t, μ s) = 1 := by rw [← Real.exp_add]; simp
  simp only [doseRetention,doseKernel,Real.exp_add]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp_rw [mul_assoc] at he
  rw [he]
  linear_combination (ξ t)*hinv

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A continuous scalar multiplier of the actual complete gain is locally
integrable. The finite response supplies the measurable world input. -/
theorem PhysicalGlobalData.gain_mul_integrable (G : PhysicalGlobalData N n T Λ)
    (f : ℝ → ℝ) (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ G.gain s*f s) volume 0 t := by
  let D := G.toFinite ⟨t,ht⟩
  have h := gain_path_integrable G.data G.regular ht
    (D.world.input (D.coupledHistory false).val)
    (D.world.measurable _ (D.coupledHistory false).property)
    (fun s hs ↦ by
      simpa only [PhysicalWorld.input,max_eq_left hs.1] using
        D.world.nonnegative _ (D.coupledHistory false).property s hs)
    G.state G.state.continuous (fun s _ j ↦ (G.realPath s).property.2 j) f hf
  apply h.congr
  intro s hs
  rw [uIoc_of_le ht] at hs
  have he := physicalGlobal_input_eq G (⟨t,ht⟩ : ℝ≥0) s ⟨hs.1.le,hs.2⟩
  simp only [PhysicalGlobalData.gain,he]
  rfl

def nativeWriterLoss (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (s : ℝ) : ℝ :=
  writerLoss G.data.β (G.gain s) (G.p s j) (G.x s j) (G.x s i)

def nativeWriterForcing (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (s : ℝ) : ℝ :=
  writerForcing G.data.β (G.gain s) (G.p s j)
    (G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i))
    (∑ l ∈ Finset.univ.erase j, G.W s i l*G.x s l) (G.x s i)

theorem nativeWriterLoss_integrable (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (nativeWriterLoss G i j) volume 0 t := by
  have hp : Continuous (fun s ↦ G.p s j) :=
    presence_path_continuous G.data G.regular G.state G.state.continuous
      (fun s k ↦ (G.realPath s).property.2 k) j
  apply G.gain_mul_integrable
    (fun s ↦ (1-G.data.β)*G.p s j*G.x s j+G.data.β*G.x s i) ?_ ht
  unfold PhysicalGlobalData.x mindActivity
  fun_prop

theorem nativeWriter_drift (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (s : ℝ) :
    assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j)) =
      nativeWriterForcing G i j s-nativeWriterLoss G i j s*G.W s i j :=
  assembled_writer_forcing_loss _ _ _ _ _ _

theorem nativeWriterForcing_integrable (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (nativeWriterForcing G i j) volume 0 t := by
  have h := (physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) le_rfl ht).add
    ((nativeWriterLoss_integrable G i j ht).mul_continuousOn
      (((continuous_apply (.inl (i,j))).comp G.state.continuous).continuousOn))
  apply h.congr
  intro s _
  change assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j))+
    nativeWriterLoss G i j s*G.W s i j = nativeWriterForcing G i j s
  rw [nativeWriter_drift]
  ring

/-- The full single-column native writer on its own continuing physical path,
with all other columns in the forcing and the actual gain in both writers. -/
theorem nativeWriter_kernel (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {t : ℝ} (ht : 0 ≤ t) :
    G.W t i j = doseRetention (nativeWriterLoss G i j) t*G.W 0 i j+
      (∫ s in (0 : ℝ)..t, doseKernel (nativeWriterLoss G i j) t s*nativeWriterForcing G i j s)+
      (G.driver t.toNNReal (.inl (i,j))-∫ s in (0 : ℝ)..t,
        doseKernel (nativeWriterLoss G i j) t s*nativeWriterLoss G i j s*
          G.driver s.toNNReal (.inl (i,j))) := by
  apply linear_variation_kernel ht _ _ _ _ (nativeWriterLoss_integrable G i j ht)
    (nativeWriterForcing_integrable G i j ht) (by unfold PhysicalGlobalData.W mindRelation; fun_prop)
    (by fun_prop)
  intro s hs
  have he := physicalGlobal_coordinate_equation G s hs.1 (.inl (i,j))
  simp only [add_zero] at he
  change G.W s i j = _ at he
  rw [he]
  congr 2
  apply intervalIntegral.integral_congr
  intro z _
  exact nativeWriter_drift G i j z


/-- The existing complete projected writer, on any later physical interval.
This subtracts two already proved integral equations on the same path. -/
theorem ProjectedHistory.row_increment (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin N → ℝ) {t0 t1 : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) :
    row G i b t1 = row G i b t0+
      (∫ s in t0..t1,forcing G i b s-loss G i s*row G i b s)+
        (noise G i b t1-noise G i b t0) := by
  have hi := (forcing_integrable G i b (h0.trans h01)).sub
    ((loss_integrable G i (h0.trans h01)).mul_continuousOn (row_continuous G i b).continuousOn)
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (by rw [uIcc_of_le h0,uIcc_of_le (h0.trans h01)]; exact Icc_subset_Icc le_rfl h01))
    (hi.mono_set (by rw [uIcc_of_le h01,uIcc_of_le (h0.trans h01)]; exact Icc_subset_Icc h0 le_rfl))
  have h1 := row_equation G i b (h0.trans h01)
  have h2 := row_equation G i b h0
  linarith only [h1,h2,hs]

/-- Stable-kernel variation on any phase of the existing native projected
writer. The innovation is the actual increment from that phase's start. -/
theorem ProjectedHistory.exposure_history_between (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin N → ℝ) {t0 t : ℝ} (h0 : 0 ≤ t0) (ht : 0 ≤ t) :
    let mu := fun s ↦ loss G i (t0+s)
    let F := fun s ↦ forcing G i b (t0+s)
    let xi := fun s ↦ noise G i b (t0+s)-noise G i b t0
    row G i b (t0+t) = doseRetention mu t*row G i b t0+
      (∫ s in (0 : ℝ)..t,doseKernel mu t s*F s)+
        (xi t-∫ s in (0 : ℝ)..t,doseKernel mu t s*mu s*xi s) := by
  dsimp only
  have htop : 0 ≤ t0+t := add_nonneg h0 ht
  have shiftInt (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 (t0+t)) :
      IntervalIntegrable (fun s ↦ f (t0+s)) volume 0 t := by
    have hsub : IntervalIntegrable f volume t0 (t0+t) := hf.mono_set (by
      rw [uIcc_of_le (le_add_of_nonneg_right ht),uIcc_of_le htop]
      exact Icc_subset_Icc h0 le_rfl)
    simpa only [sub_self,add_sub_cancel_left] using hsub.comp_add_left t0
  apply linear_variation_kernel ht _ _ _ _
    (shiftInt _ (loss_integrable G i htop)) (shiftInt _ (forcing_integrable G i b htop))
    ((row_continuous G i b).comp (by fun_prop))
    (((noise_continuous G i b).comp (by fun_prop)).sub continuous_const)
  intro s hs
  have he := row_increment G i b h0 (le_add_of_nonneg_right hs.1)
  have hi := intervalIntegral.integral_comp_add_left
    (fun z ↦ forcing G i b z-loss G i z*row G i b z) t0 (a := 0) (b := s)
  simp only [add_zero] at hi
  dsimp only [Function.comp_apply,Pi.sub_apply]
  rw [hi]
  exact he

end
end MindFormal
