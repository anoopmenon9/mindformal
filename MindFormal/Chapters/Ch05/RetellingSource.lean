import MindFormal.Chapters.Ch05.RetellingOwn
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Retelling
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def sourceMajorant (G : PhysicalGlobalData N n T Λ) (i j l : Fin N) (s : ℝ) :=
  G.gain s*|G.p s j-G.p s l| *((1-G.data.β)*|actualError G i s|+G.data.β*G.x s i)

theorem sourceMajorant_integrable (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j l : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (sourceMajorant (E.supportHistory ω) i j l) volume 0 t := by
  let G := E.supportHistory ω
  have hp (k : Fin N) : Continuous (fun s ↦ G.p s k) :=
    presence_path_continuous G.data G.regular G.state G.state.continuous
      (fun s m ↦ (G.realPath s).property.2 m) k
  have hx : Continuous (fun s ↦ G.x s i) := by unfold PhysicalGlobalData.x mindActivity; fun_prop
  have hb : IntervalIntegrable (fun s ↦ G.gain s*((G.p s j-G.p s l)*(G.data.β*G.x s i))) volume 0 t :=
    G.gain_mul_integrable _ (((hp j).sub (hp l)).mul (continuous_const.mul hx)) ht
  have hc : IntervalIntegrable (fun s ↦ G.gain s*(|G.p s j-G.p s l| *(G.data.β*G.x s i))) volume 0 t :=
    G.gain_mul_integrable _ (((hp j).sub (hp l)).abs.mul (continuous_const.mul hx)) ht
  apply (((sourceForcing_integrable G i j l ht).sub hb).abs.add hc).congr
  intro s _
  change |sourceForcing G i j l s-G.gain s*((G.p s j-G.p s l)*(G.data.β*G.x s i))|+
    G.gain s*(|G.p s j-G.p s l| *(G.data.β*G.x s i)) = sourceMajorant G i j l s
  have he : sourceForcing G i j l s-G.gain s*((G.p s j-G.p s l)*(G.data.β*G.x s i)) =
      G.gain s*(G.p s j-G.p s l)*(1-G.data.β)*actualError G i s := by unfold sourceForcing; ring
  have hβ1 : 0 ≤ 1-G.data.β := sub_nonneg.mpr E.admission.binding_lt_one.le
  rw [he,abs_mul,abs_mul,abs_mul,abs_of_nonneg (ProjectedHistory.own_gain_pos E ω s).le,
    abs_of_nonneg hβ1]
  unfold sourceMajorant
  ring

theorem source_forcing_bound (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j l : Fin N) (s : ℝ) :
    |sourceForcing (E.supportHistory ω) i j l s| ≤ sourceMajorant (E.supportHistory ω) i j l s := by
  let G := E.supportHistory ω
  have hx : 0 ≤ G.x s i := (G.realPath s).property.1 i
  have hβ : 0 ≤ G.data.β := E.admission.binding_positive.le
  have hm : 0 ≤ G.gain s := (ProjectedHistory.own_gain_pos E ω s).le
  have hβ1 : 0 ≤ 1-G.data.β := sub_nonneg.mpr E.admission.binding_lt_one.le
  change |G.gain s*(G.p s j-G.p s l)*((1-G.data.β)*actualError G i s+G.data.β*G.x s i)| ≤ _
  rw [abs_mul,abs_mul,abs_of_nonneg hm]
  change _ ≤ G.gain s * |G.p s j-G.p s l| * _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hm (abs_nonneg _))
  calc
    _ ≤ |(1-G.data.β)*actualError G i s|+|G.data.β*G.x s i| := abs_add_le _ _
    _ = _ := by rw [abs_mul,abs_of_nonneg hβ1,abs_of_nonneg (mul_nonneg hβ hx)]

/-- F2.6 on the complete original sender contrast, with its own receiver
clock and the approximate-presence kernel; no independence is used. -/
theorem source_comparison (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j l : Fin N) {t noise : ℝ} (ht : 0 ≤ t)
    (hn : ∀ s ∈ Icc 0 t, |sourceNoise (E.supportHistory ω) i j l s| ≤ noise) :
    let G := E.supportHistory ω
    |source G i j l t-doseRetention (ProjectedHistory.loss G i) t*source G i j l 0| ≤
      (∫ s in (0 : ℝ)..t, doseKernel (ProjectedHistory.loss G i) t s*sourceMajorant G i j l s)+2*noise := by
  dsimp only
  let G := E.supportHistory ω
  have he : source G i j l t-doseRetention (ProjectedHistory.loss G i) t*source G i j l 0 =
      doseRetention (ProjectedHistory.loss G i) t*(0 : ℝ)+
        (∫ s in (0 : ℝ)..t, doseKernel (ProjectedHistory.loss G i) t s*sourceForcing G i j l s)+
        (sourceNoise G i j l t-∫ s in (0 : ℝ)..t,
          doseKernel (ProjectedHistory.loss G i) t s*ProjectedHistory.loss G i s*sourceNoise G i j l s) := by
    have h := source_history G i j l ht
    linarith
  have hb := damped_vector_bound ht (ProjectedHistory.loss_integrable G i ht)
    (fun s _ ↦ (mul_nonneg (ProjectedHistory.own_gain_pos E ω s).le
      (mul_nonneg E.admission.binding_positive.le ((G.realPath s).property.1 i))))
    (sourceNoise_continuous G i j l).continuousOn
    (by simpa only [Real.norm_eq_abs] using hn) he
  have hf : forcingBill (ProjectedHistory.loss G i) (sourceForcing G i j l) t ≤
      ∫ s in (0 : ℝ)..t, doseKernel (ProjectedHistory.loss G i) t s*sourceMajorant G i j l s := by
    apply intervalIntegral.integral_mono_on ht
      ((sourceForcing_integrable G i j l ht).norm.continuousOn_mul
        (doseKernel_continuousOn (ProjectedHistory.loss_integrable G i ht)))
      ((sourceMajorant_integrable E ω i j l ht).continuousOn_mul
        (doseKernel_continuousOn (ProjectedHistory.loss_integrable G i ht)))
    intro s _
    exact mul_le_mul_of_nonneg_left (source_forcing_bound E ω i j l s)
      (doseKernel_pos _ _ _).le
  simp only [Real.norm_eq_abs,abs_zero,mul_zero,zero_add] at hb
  exact hb.trans (add_le_add hf le_rfl)
end
end MindFormal.Retelling
