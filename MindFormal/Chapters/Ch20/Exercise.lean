import MindFormal.Chapters.Ch20.CaptureBounds
import MindFormal.Run.ProjectedHistory

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.Exercise
noncomputable section
open Set MeasureTheory ProbabilityTheory ProjectedHistory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The fixed column direction e_j-e_k, including the zero direction. -/
def direction (j k : Fin N) : Fin N → ℝ :=
  fun l ↦ (if l = j then 1 else 0) - (if l = k then 1 else 0)

theorem direction_read (j k : Fin N) (x : Fin N → ℝ) :
    (∑ l, direction j k l * x l) = x j-x k := by
  simp only [direction,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
  simp

/-- CA7's signed discounted forcing, with the realized moving dose. -/
def forcingDose (G : PhysicalGlobalData N n T Λ) (i j k : Fin N) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, doseKernel (loss G i) t s * forcing G i (direction j k) s

/-- CA7's actual by-parts innovation term. The future-dose kernel is
used only in an ordinary time integral. -/
def dampedNoise (G : PhysicalGlobalData N n T Λ) (i j k : Fin N) (t : ℝ) : ℝ :=
  noise G i (direction j k) t - ∫ s in (0 : ℝ)..t,
    doseKernel (loss G i) t s * loss G i s * noise G i (direction j k) s

/-- CA6: subtracting the two actual II coordinates retains the full
receiver error and both signed writers. -/
theorem contrast_drift (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) (t : ℝ) :
    let G := E.supportHistory ω
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j)) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,k)) =
      G.gain t * (((1-G.data.β)*actualError G i t+G.data.β*G.x t i) *
        (G.p t j-G.p t k) - G.data.β*G.x t i*(G.W t i j-G.W t i k)) := by
  have h := ProjectedHistory.drift (E.supportHistory ω) i (direction j k) t
  simp only [direction_read,forcing,loss,row,direction_read] at h
  dsimp only
  rw [h]
  ring

/-- CA6: positive gain cancels in all three signs of the actual drift. -/
theorem contrast_drift_signs (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) (t : ℝ) :
    let G := E.supportHistory ω
    let D := assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j)) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,k))
    let F := ((1-G.data.β)*actualError G i t+G.data.β*G.x t i)*(G.p t j-G.p t k) -
      G.data.β*G.x t i*(G.W t i j-G.W t i k)
    (0 < D ↔ 0 < F) ∧ (D = 0 ↔ F = 0) ∧ (D < 0 ↔ F < 0) := by
  dsimp only
  rw [contrast_drift]
  have hp := own_gain_pos E ω t
  exact ⟨mul_pos_iff_of_pos_left hp,
    by rw [mul_eq_zero,or_iff_right hp.ne'],
    ⟨fun h ↦ by
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg hp.le (le_of_not_gt hn))) h,
      mul_neg_of_pos_of_neg hp⟩⟩

/-- CA7: the exact native history identity at e_j-e_k. This specializes
the existing projected identity; no second integrating-factor proof is used. -/
theorem contrast_history (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    let G := E.supportHistory ω
    G.W t i j-G.W t i k = doseRetention (loss G i) t * (G.W 0 i j-G.W 0 i k) +
      forcingDose G i j k t + dampedNoise G i j k t := by
  simpa only [row,direction_read,forcingDose,dampedNoise] using
    exposure_history_kernel (E.supportHistory ω) i (direction j k) ht

/-- CA7: L26's by-parts bound gives exactly the requested 2b allowance
for a contrast, even when its dose depends on the whole noisy history. -/
theorem contrast_noise_bound (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) {t b : ℝ} (ht : 0 ≤ t)
    (hN : ∀ s ∈ Icc 0 t, |noise (E.supportHistory ω) i (direction j k) s| ≤ b) :
    |dampedNoise (E.supportHistory ω) i j k t| ≤ 2*b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hN 0 ⟨le_rfl,ht⟩)
  have h := damped_noise_bound ht (loss_integrable (E.supportHistory ω) i ht)
    (fun s _ ↦ own_loss_nonneg E ω i s)
    (noise_continuous (E.supportHistory ω) i (direction j k)).continuousOn
    (by simpa only [Real.norm_eq_abs] using hN)
  simp only [smul_eq_mul,Real.norm_eq_abs] at h
  change |dampedNoise (E.supportHistory ω) i j k t| ≤ _ at h
  have hp : 0 < doseRetention (loss (E.supportHistory ω) i) t := Real.exp_pos _
  nlinarith

/-- CA8: all three sufficient signed tests, with the full native
retained component, signed forcing and the common 2b allowance. -/
theorem endpoint_tests (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) {t b need : ℝ} (ht : 0 ≤ t)
    (hN : ∀ s ∈ Icc 0 t, |noise (E.supportHistory ω) i (direction j k) s| ≤ b) :
    let G := E.supportHistory ω
    let r := doseRetention (loss G i) t
    let w0 := G.W 0 i j-G.W 0 i k
    (need ≤ r*w0+forcingDose G i j k t-2*b → need ≤ G.W t i j-G.W t i k) ∧
    (r*w0+forcingDose G i j k t+2*b < need → G.W t i j-G.W t i k < need) ∧
    ((1-r)*w0+2*b < forcingDose G i j k t → w0 < G.W t i j-G.W t i k) := by
  dsimp only
  have he := contrast_history E ω i j k ht
  have hn := abs_le.mp (contrast_noise_bound E ω i j k ht hN)
  refine ⟨fun h ↦ ?_,fun h ↦ ?_,fun h ↦ ?_⟩ <;> dsimp only at he <;> nlinarith

/-- CA8's exact endpoint tests retain the realized Z rather than an
allowance. Retention is signed; a large reversal is not retention. -/
theorem exact_endpoint_tests (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) {t need : ℝ} (ht : 0 ≤ t) :
    let G := E.supportHistory ω
    let r := doseRetention (loss G i) t
    let w0 := G.W 0 i j-G.W 0 i k
    (need ≤ G.W t i j-G.W t i k ↔ need ≤ r*w0+forcingDose G i j k t+dampedNoise G i j k t) ∧
    (G.W t i j-G.W t i k < need ↔ r*w0+forcingDose G i j k t+dampedNoise G i j k t < need) ∧
    (w0 < G.W t i j-G.W t i k ↔ (1-r)*w0 < forcingDose G i j k t+dampedNoise G i j k t) := by
  dsimp only
  rw [contrast_history E ω i j k ht]
  refine ⟨Iff.rfl,Iff.rfl,?_⟩
  constructor <;> intro h <;> nlinarith

/-- CA8's lower forcing comparison, integrated with the exact dose
kernel. Every integrability requirement is derived from the actual writer. -/
theorem forcing_dose_lower (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) {t w : ℝ} (ht : 0 ≤ t)
    (hF : ∀ s ∈ Icc 0 t, loss (E.supportHistory ω) i s * w ≤
      forcing (E.supportHistory ω) i (direction j k) s) :
    (1-doseRetention (loss (E.supportHistory ω) i) t)*w ≤
      forcingDose (E.supportHistory ω) i j k t := by
  let G := E.supportHistory ω
  have hi := loss_integrable G i ht
  rw [← doseKernel_loss_mass hi,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on ht ((doseKernel_loss_integrable hi).mul_const w)
    ((forcing_integrable G i (direction j k) ht).continuousOn_mul (doseKernel_continuousOn hi))
  intro s hs
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hF s hs)
    (doseKernel_pos (loss G i) t s).le

theorem forcing_dose_upper (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) {t w : ℝ} (ht : 0 ≤ t)
    (hF : ∀ s ∈ Icc 0 t, forcing (E.supportHistory ω) i (direction j k) s ≤
      loss (E.supportHistory ω) i s * w) :
    forcingDose (E.supportHistory ω) i j k t ≤
      (1-doseRetention (loss (E.supportHistory ω) i) t)*w := by
  let G := E.supportHistory ω
  have hi := loss_integrable G i ht
  rw [← doseKernel_loss_mass hi,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on ht
    ((forcing_integrable G i (direction j k) ht).continuousOn_mul (doseKernel_continuousOn hi))
    ((doseKernel_loss_integrable hi).mul_const w)
  intro s hs
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hF s hs)
    (doseKernel_pos (loss G i) t s).le

/-- CA8: the two forcing holds give the two discounted convex bounds,
with the original signed entering contrast and the same 2b noise price. -/
theorem forcing_comparisons (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) {t b w : ℝ} (ht : 0 ≤ t)
    (hN : ∀ s ∈ Icc 0 t, |noise (E.supportHistory ω) i (direction j k) s| ≤ b) :
    let G := E.supportHistory ω
    let r := doseRetention (loss G i) t
    let w0 := G.W 0 i j-G.W 0 i k
    ((∀ s ∈ Icc 0 t, loss G i s * w ≤ forcing G i (direction j k) s) →
      r*w0+(1-r)*w-2*b ≤ G.W t i j-G.W t i k) ∧
    ((∀ s ∈ Icc 0 t, forcing G i (direction j k) s ≤ loss G i s * w) →
      G.W t i j-G.W t i k ≤ r*w0+(1-r)*w+2*b) := by
  dsimp only
  have he := contrast_history E ω i j k ht
  have hn := abs_le.mp (contrast_noise_bound E ω i j k ht hN)
  constructor
  · intro hf
    have h := forcing_dose_lower E ω i j k ht hf
    dsimp only at he
    linarith
  · intro hf
    have h := forcing_dose_upper E ω i j k ht hf
    dsimp only at he
    linarith

/-- CA9: equal actual sender presences make the entire discounted
forcing zero, regardless of reward or receiver prediction error. -/
theorem absent_forcing_dose (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) {t : ℝ} (ht : 0 ≤ t)
    (hC : ∀ s ∈ Icc 0 t, (E.supportHistory ω).p s j = (E.supportHistory ω).p s k) :
    forcingDose (E.supportHistory ω) i j k t = 0 := by
  rw [forcingDose]
  calc
    _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      dsimp only
      rw [absent_projected_forcing _ i (direction j k) s (by
        rw [direction_read,hC s hs,sub_self]),mul_zero]
    _ = 0 := intervalIntegral.integral_zero

/-- CA9: retaining a positive fraction of the homogeneous initial
component is exactly a logarithmic dose test. No constant rate is assumed. -/
theorem retained_fraction_iff (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i : Fin N) (t : ℝ) {z : ℝ} (hz : 0 < z) :
    z ≤ doseRetention (loss (E.supportHistory ω) i) t ↔
      (∫ s in (0 : ℝ)..t, loss (E.supportHistory ω) i s) ≤ -Real.log z := by
  rw [doseRetention,← Real.log_le_iff_le_exp hz]
  constructor <;> intro h <;> linarith

/-- CA9: the dose dominates actual receiver residence. This is L26's
proved own-run residence inequality, with the primitive gain floor. -/
theorem receiver_residence (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i : Fin N) {t α : ℝ} (ht : 0 ≤ t) (hα : 0 < α) :
    E.mind.β * E.mind.gain 0 * α *
      awarenessResidence (fun s ↦ (E.supportHistory ω).x s i) α t ≤
      ∫ s in (0 : ℝ)..t, loss (E.supportHistory ω) i s :=
  residence_dose_own E ω i ht hα

/-- A pointwise forcing ceiling gives its actual discounted integral.
Signed ceilings are allowed; their integrability is a comparison hold. -/
theorem forcing_envelope (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) {t : ℝ} (ht : 0 ≤ t) (upper : ℝ → ℝ)
    (hu : IntervalIntegrable upper volume 0 t)
    (hF : ∀ s ∈ Icc 0 t, forcing (E.supportHistory ω) i (direction j k) s ≤ upper s) :
    forcingDose (E.supportHistory ω) i j k t ≤
      ∫ s in (0 : ℝ)..t, doseKernel (loss (E.supportHistory ω) i) t s * upper s := by
  apply intervalIntegral.integral_mono_on ht
    ((forcing_integrable _ i (direction j k) ht).continuousOn_mul
      (doseKernel_continuousOn (loss_integrable _ i ht)))
    (hu.continuousOn_mul (doseKernel_continuousOn (loss_integrable _ i ht)))
  intro s hs
  exact mul_le_mul_of_nonneg_left (hF s hs) (doseKernel_pos _ _ _).le

/-- CA9: the exposure deadline with a possibly nonzero signed forcing
ceiling includes its discounted integral. No constant rate or continuous
awareness assumption replaces actual occupied time. -/
theorem exposure_deadline (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) {t α b need : ℝ} (ht : 0 ≤ t) (hα : 0 < α)
    (hN : ∀ s ∈ Icc 0 t, |noise (E.supportHistory ω) i (direction j k) s| ≤ b)
    (upper : ℝ → ℝ) (hu : IntervalIntegrable upper volume 0 t)
    (hF : ∀ s ∈ Icc 0 t, forcing (E.supportHistory ω) i (direction j k) s ≤ upper s)
    (hstart : 0 < (E.supportHistory ω).W 0 i j - (E.supportHistory ω).W 0 i k) :
    let G := E.supportHistory ω
    let bill := (∫ s in (0 : ℝ)..t, doseKernel (loss G i) t s * upper s)+2*b
    bill < need →
      Real.log ((G.W 0 i j-G.W 0 i k)/(need-bill))/(E.mind.β*E.mind.gain 0*α) <
        awarenessResidence (fun s ↦ G.x s i) α t →
      G.W t i j-G.W t i k < need := by
  dsimp only
  intro hgap hdeadline
  have hd := receiver_residence E ω i ht hα
  have he := contrast_history E ω i j k ht
  have hn := (abs_le.mp (contrast_noise_bound E ω i j k ht hN)).2
  have hf := forcing_envelope E ω i j k ht upper hu hF
  have hr := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hd)) hstart.le
  have hc : 0 < E.mind.β*E.mind.gain 0*α :=
    mul_pos (mul_pos E.admission.binding_positive (E.admission.gain_positive 0 le_rfl)) hα
  by_contra hnot
  apply (not_le_of_gt hdeadline)
  apply retention_survival hc hstart hgap (le_of_not_gt hnot)
  dsimp only [doseRetention] at he
  simp only [neg_mul] at *
  linarith

/-- CA9's absent-distinction deadline is the zero-forcing specialization
of the same bound. Positive initial orientation is retained explicitly. -/
theorem absent_exposure_deadline (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j k : Fin N) {t α b need : ℝ} (ht : 0 ≤ t) (hα : 0 < α)
    (hN : ∀ s ∈ Icc 0 t, |noise (E.supportHistory ω) i (direction j k) s| ≤ b)
    (hC : ∀ s ∈ Icc 0 t, (E.supportHistory ω).p s j = (E.supportHistory ω).p s k)
    (hstart : 0 < (E.supportHistory ω).W 0 i j - (E.supportHistory ω).W 0 i k)
    (hgap : 2 * b < need)
    (hdeadline : Real.log (((E.supportHistory ω).W 0 i j - (E.supportHistory ω).W 0 i k) /
      (need - 2 * b)) / (E.mind.β * E.mind.gain 0 * α) <
        awarenessResidence (fun s ↦ (E.supportHistory ω).x s i) α t) :
    (E.supportHistory ω).W t i j-(E.supportHistory ω).W t i k < need := by
  have hf : ∀ s ∈ Icc 0 t, forcing (E.supportHistory ω) i (direction j k) s ≤ (0 : ℝ) := by
    intro s hs
    rw [absent_projected_forcing _ i (direction j k) s (by
      rw [direction_read,hC s hs,sub_self])]
  simpa only [mul_zero,intervalIntegral.integral_zero,zero_add] using
    exposure_deadline E ω i j k ht hα hN (fun _ ↦ 0) intervalIntegrable_const hf hstart
      (by simpa using hgap) (by simpa using hdeadline)

/-- CA7–CA9's simultaneous scalar certificate uses L26's combined
contrast loading and its zero-loading-free price, with one enclosure
failure. The vector form is vector_allowance_event_own, unchanged. -/
theorem contrast_certificate (E : StateExperiment Ω N n T Λ J) (i j k : Fin N)
    {H : ℝ≥0} (hH : H ≤ E.horizon) {b σ ε : ℝ} (hb : 0 < b)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure)
    (he : 1 - ε ≤ E.ground.μ.real enclosure)
    (hl : ∀ ω ∈ enclosure,
      E.LinearLoadingBound (rowFunctional i (direction j k)) H σ ω) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1-min 1 (ε+ItoFiltration.projectedNoisePrice b σ H) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
        |dampedNoise (E.supportHistory ω) i j k t| ≤ 2*b := by
  obtain ⟨good,hgm,hge,_,hmass,hgood⟩ := E.linear_allowance_event
    (fun _ : Unit ↦ rowFunctional i (direction j k)) hH (fun _ ↦ b) (fun _ ↦ σ)
    (fun _ ↦ hb) enclosure hm he
  refine ⟨good,hgm,hge,by simpa using hmass,?_⟩
  intro ω hω t ht
  apply contrast_noise_bound E ω i j k ht.1
  intro s hs
  have h := hgood ω hω () (hl ω (hge hω)) s.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2))
  rw [rowFunctional_apply] at h
  exact h.le

end
end MindFormal.Exercise
