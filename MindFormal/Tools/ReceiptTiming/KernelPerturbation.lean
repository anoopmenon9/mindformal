import MindFormal.Tools.ReceiptTiming.IntegralGronwall

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory

/-- Uniform perturbation estimate after a bounded diagonal propagator has
been applied. Its exponent is the L1 coefficient error, not the length of
the later block. -/
theorem kernel_perturbation {H M B a δ : ℝ} (hH : 0≤H)
    (hM : 0≤M) (hB : 0≤B) (ha : 0≤a) (hδ : 0≤δ)
    (k D : ℝ → ℝ) (hk : Continuous k) (hD : Continuous D)
    (hk0 : ∀ t ∈ Icc 0 H,0≤k t)
    (hki : (∫ t in (0:ℝ)..H,k t)≤δ)
    (hineq : ∀ t ∈ Icc 0 H,
      D t≤a+M*(∫ s in (0:ℝ)..t,k s*(D s+B))) :
    ∀ t ∈ Icc 0 H,D t≤(a+M*B*δ)*Real.exp (M*δ) := by
  have hpart (t : ℝ) (ht : t ∈ Icc 0 H) : (∫ s in (0:ℝ)..t,k s)≤δ := by
    apply le_trans _ hki
    apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 _
      (hk.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hk0 s ⟨hs.1.le,hs.2⟩
  have hsplit (t : ℝ) :
      M*(∫ s in (0:ℝ)..t,k s*(D s+B))=
        (∫ s in (0:ℝ)..t,(M*k s)*D s)+M*B*(∫ s in (0:ℝ)..t,k s) := by
    have he : (fun s ↦ k s*(D s+B))=(fun s ↦ k s*D s)+(fun s ↦ B*k s) := by
      funext s; dsimp; ring
    have hMi : (∫ s in (0:ℝ)..t,M*k s*D s)=M*(∫ s in (0:ℝ)..t,k s*D s) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      ring
    rw [hMi,he]
    change M*(∫ s in (0:ℝ)..t,k s*D s+B*k s)=_
    rw [intervalIntegral.integral_add (f:=fun s ↦ k s*D s) (g:=fun s ↦ B*k s)
      ((hk.mul hD).intervalIntegrable _ _)
      ((hk.const_mul B).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
    ring
  have hG := integral_gronwall (A:=a+M*B*δ) hH
    (fun t ↦ M*k t) D (hk.const_mul M) hD
    (fun t ht ↦ mul_nonneg hM (hk0 t ht)) (fun t ht ↦ by
      have hh := hineq t ht
      rw [hsplit] at hh
      have hi := mul_le_mul_of_nonneg_left (hpart t ht) (mul_nonneg hM hB)
      linarith)
  intro t ht
  apply (hG t ht).trans
  rw [intervalIntegral.integral_const_mul]
  gcongr
  exact hpart t ht

end
end MindFormal.ReceiptTiming
