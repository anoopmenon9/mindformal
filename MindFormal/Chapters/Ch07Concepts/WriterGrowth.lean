import MindFormal.Run.NativeWriterKernel
import MindFormal.Chapters.Ch10.WriterBudget
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Complete relation growth with its actual moving gain, and the named
fixed-training comparison parameterized by the realized gain dose. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

/-- Full BF2.2 on the original own-noise path. The complete column loss,
other-column prediction, both writers and moving gain are retained. -/
theorem native_writer_growth {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (z : Ω) (i j : Fin N)
    {H Wlow χ : ℝ} (hH : 0 ≤ H)
    (reserve : ∀ s ∈ Icc 0 H,
      nativeWriterLoss (E.supportHistory z) i j s*Wlow ≤ 
        nativeWriterForcing (E.supportHistory z) i j s)
    (hnoise : ∀ s ∈ Icc 0 H,|(E.supportHistory z).driver s.toNNReal (.inl (i,j))| ≤ χ) :
    let G := E.supportHistory z
    G.W H i j-G.W 0 i j ≥ (Wlow-G.W 0 i j)*
      (1-Real.exp (-∫ s in (0:ℝ)..H,nativeWriterLoss G i j s))-2*χ := by
  intro G
  let μ := nativeWriterLoss G i j
  let F := nativeWriterForcing G i j
  let ξ := fun s : ℝ ↦ G.driver s.toNNReal (.inl (i,j))
  have hμ : IntervalIntegrable μ volume 0 H := nativeWriterLoss_integrable G i j hH
  have hF := nativeWriterForcing_integrable G i j hH
  have hμ0 s (_hs : s ∈ Icc 0 H) : 0 ≤ μ s := by
    have hβ := E.admission.binding_positive
    have hβ1 := E.admission.binding_lt_one
    change 0<G.data.β at hβ
    change G.data.β<1 at hβ1
    exact mul_nonneg (ProjectedHistory.own_gain_pos E z s).le
      (add_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (E.admission.presence_nonnegative _
          (fun l ↦ ((G.realPath s).property.2 j l)))) ((G.realPath s).property.1 j))
        (mul_nonneg hβ.le ((G.realPath s).property.1 i)))
  have hN := damped_noise_bound hH hμ hμ0 (ξ := ξ) (b := χ)
    (by fun_prop) (fun s hs ↦ by simpa [Real.norm_eq_abs,ξ] using hnoise s hs)
  have hI : Wlow*(1-doseRetention μ H) ≤ 
      ∫ s in (0:ℝ)..H,doseKernel μ H s*F s := by
    calc
      _ = ∫ s in (0:ℝ)..H,doseKernel μ H s*(μ s*Wlow) := by
        simp_rw [← mul_assoc]
        rw [intervalIntegral.integral_mul_const,doseKernel_loss_mass hμ]
        ring
      _  ≤  _ := intervalIntegral.integral_mono_on hH
        (by simpa only [mul_assoc] using (doseKernel_loss_integrable hμ).mul_const Wlow)
        (hF.continuousOn_mul (doseKernel_continuousOn hμ))
        (fun s hs ↦ mul_le_mul_of_nonneg_left (reserve s hs) (doseKernel_pos μ H s).le)
  have hχ : 0 ≤ χ := (abs_nonneg (ξ 0)).trans (hnoise 0 ⟨le_rfl,hH⟩)
  have hr : 0<doseRetention μ H := Real.exp_pos _
  have hbound : |ξ H-∫ s in (0:ℝ)..H,doseKernel μ H s*μ s*ξ s| ≤ 2*χ := by
    have he : (∫ s in (0:ℝ)..H,(doseKernel μ H s*μ s) • ξ s)=
        ∫ s in (0:ℝ)..H,doseKernel μ H s*μ s*ξ s := by rfl
    rw [he,Real.norm_eq_abs] at hN
    exact hN.trans (by nlinarith)
  have he := nativeWriter_kernel G i j hH
  change G.W H i j=doseRetention μ H*G.W 0 i j+
    (∫ s in (0:ℝ)..H,doseKernel μ H s*F s)+
      (ξ H-∫ s in (0:ℝ)..H,doseKernel μ H s*μ s*ξ s) at he
  change G.W H i j-G.W 0 i j ≥ (Wlow-G.W 0 i j)*(1-doseRetention μ H)-2*χ
  linarith [(abs_le.mp hbound).1]

/-- BF2.4 derives the complete held-coefficient writer curve from its
integral equation. M is integrable and may vary on the whole interval;
no constant-gain hypothesis is present. -/
theorem varying_gain_dose {H L C F : ℝ} (hH : 0 ≤ H) (hL : 0<L)
    (M w : ℝ → ℝ) (hM : IntervalIntegrable M volume 0 H) (hw : Continuous w)
    (equation : ∀ s ∈ Icc 0 H,w s=(∫ t in (0:ℝ)..s,M t*(C*F-L*w t))) :
    w H=C*F/L*(1-Real.exp (-L*∫ t in (0:ℝ)..H,M t)) := by
  let μ := fun s ↦ M s*L
  let f := fun s ↦ M s*(C*F)
  have hμ : IntervalIntegrable μ volume 0 H := hM.mul_const L
  have hf : IntervalIntegrable f volume 0 H := hM.mul_const (C*F)
  have he := linear_variation_kernel (W0 := 0) hH w (fun _ ↦ 0) μ f hμ hf hw
    continuous_const (fun s hs ↦ by
      simpa only [zero_add,add_zero] using (equation s hs).trans
        (congrArg (fun u : ℝ ↦ u) (intervalIntegral.integral_congr fun t _ ↦ by dsimp [f,μ]; ring)))
  have hforce : (∫ s in (0:ℝ)..H,doseKernel μ H s*f s)=
      C*F/L*(1-doseRetention μ H) := by
    calc
      _ = (∫ s in (0:ℝ)..H,doseKernel μ H s*μ s)*(C*F/L) := by
        rw [← intervalIntegral.integral_mul_const]
        apply intervalIntegral.integral_congr
        intro s _
        change doseKernel μ H s*(M s*(C*F))=(doseKernel μ H s*(M s*L))*(C*F/L)
        generalize doseKernel μ H s=k
        field_simp
      _ = _ := by rw [doseKernel_loss_mass hμ]; ring
  simp only [mul_zero,sub_zero,intervalIntegral.integral_zero,add_zero] at he
  rw [hforce] at he
  have hd : doseRetention μ H=Real.exp (-L*∫ t in (0:ℝ)..H,M t) := by
    unfold doseRetention μ
    rw [intervalIntegral.integral_mul_const]
    congr 1
    ring
  simpa only [hd,zero_add] using he

end
end MindFormal.Concepts
