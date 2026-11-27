import MindFormal.Chapters.Ch17.PartnerCertificate
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.PartnerInformation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- I's probe margin retains its complete targets and original innovation
plus regulator. In the entry's off-reflection corner this is its raw noise
contrast, with the exact 2b price. A relation sign is never a target premise. -/
theorem probe_activity {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {H gap allowance : ℝ} (hH : 0 ≤ H)
    (target_gap : ∀ t ∈ Icc 0 H, gap ≤
      (E.supportHistory ω).target i t-(E.supportHistory ω).target j t)
    (innovation : ∀ t ∈ Icc 0 H,
      |E.supportInnovation ω i t-E.supportInnovation ω j t| ≤ allowance) :
    let G := E.supportHistory ω
    Real.exp (-G.data.activity.ν*H)*(G.x 0 i-G.x 0 j)+
      gap*(1-Real.exp (-G.data.activity.ν*H))-2*allowance ≤ G.x H i-G.x H j := by
  dsimp only
  let G := E.supportHistory ω
  let A := fun t ↦ E.supportInnovation ω i t-E.supportInnovation ω j t
  have hA : Continuous A := by
    unfold A StateExperiment.supportInnovation
    fun_prop
  have hsi : Continuous (E.supportInnovation ω i) := by
    unfold StateExperiment.supportInnovation
    fun_prop
  have hsj : Continuous (E.supportInnovation ω j) := by
    unfold StateExperiment.supportInnovation
    fun_prop
  have hTi := (G.target_integrable i hH).sub (hsi.intervalIntegrable 0 H)
  have hTj := (G.target_integrable j hH).sub (hsj.intervalIntegrable 0 H)
  have hd : G.x H i-G.x H j =
      expConv G.data.activity.ν (G.x 0 i-G.x 0 j)
        (fun t ↦ G.target i t-G.target j t-A t) H+A H := by
    rw [E.support_integrating_factor ω i H hH,E.support_integrating_factor ω j H hH]
    rw [expConv_eq,expConv_eq,expConv_eq]
    have hit := hTi.continuousOn_mul (g := fun t ↦ Real.exp (-G.data.activity.ν*(H-t))) (by fun_prop)
    have hjt := hTj.continuousOn_mul (g := fun t ↦ Real.exp (-G.data.activity.ν*(H-t))) (by fun_prop)
    have he : (∫ t in (0 : ℝ)..H, Real.exp (-G.data.activity.ν*(H-t))*(G.target i t-G.target j t-A t)) =
        (∫ t in (0 : ℝ)..H, Real.exp (-G.data.activity.ν*(H-t))*(G.target i t-E.supportInnovation ω i t))-
        (∫ t in (0 : ℝ)..H, Real.exp (-G.data.activity.ν*(H-t))*(G.target j t-E.supportInnovation ω j t)) := by
      rw [← intervalIntegral.integral_sub hit hjt]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [A]
      ring
    rw [he]
    dsimp only [A]
    ring
  have hmono := expConv_mono G.data.activity.ν_pos hH (le_rfl : G.x 0 i-G.x 0 j ≤ _)
    (T := fun _ ↦ gap-allowance) (T' := fun t ↦ G.target i t-G.target j t-A t)
    intervalIntegrable_const ((G.target_integrable i hH).sub (G.target_integrable j hH) |>.sub
      (hA.intervalIntegrable 0 H)) (by
      intro t ht
      have hn := (abs_le.mp (innovation t ht)).2
      have hg := target_gap t ht
      change gap-allowance ≤ G.target i t-G.target j t-A t
      dsimp only [A]
      linarith)
  rw [expConv_eq,intervalIntegral.integral_mul_const] at hmono
  have hk := expKernel_integral G.data.activity.ν_pos H
  have he : G.data.activity.ν*((∫ t in (0 : ℝ)..H, Real.exp (-G.data.activity.ν*(H-t)))*(gap-allowance)) =
      (gap-allowance)*(1-Real.exp (-G.data.activity.ν*H)) := by rw [← mul_assoc,hk]; ring
  rw [he] at hmono
  rw [hd]
  have hn := (abs_le.mp (innovation H ⟨hH,le_rfl⟩)).1
  have hb : 0 ≤ allowance := (abs_nonneg _).trans (innovation 0 ⟨le_rfl,hH⟩)
  have hex : 0 < Real.exp (-G.data.activity.ν*H) := Real.exp_pos _
  change -allowance ≤ A H at hn
  nlinarith [mul_nonneg hex.le hb]

end
end MindFormal.PartnerInformation
