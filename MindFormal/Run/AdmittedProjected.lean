import MindFormal.Run.ProjectedHistory
import MindFormal.Run.ChapterBundles
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ProjectedHistory
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N n : ℕ} {T Λ D : Type*} [Fintype T] [Fintype Λ] [Fintype D]

theorem admitted_loss_nonneg {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (t : ℝ) :
    0 ≤ loss (E.data.toPhysicalBrownianData.globalData ω) i t := by
  apply mul_nonneg
  · exact (E.admission.gain_positive _ fun _ _ ↦ abs_nonneg _).le
  · exact mul_nonneg E.admission.binding_positive.le
      (((E.data.toPhysicalBrownianData.globalData ω).realPath t).property.1 i)

/-- PV20.1.3 on the original admitted constant-noise experiment. Group
members use their actual encountered world via AdmittedGroup.member. -/
theorem vector_bill_admitted {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
    {t allowance : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc 0 t, ‖vectorNoise (E.data.toPhysicalBrownianData.globalData ω) i b s‖ ≤
      allowance) :
    let G := E.data.toPhysicalBrownianData.globalData ω
    ‖vector G i b t‖ ≤ doseRetention (loss G i) t * ‖vector G i b 0‖ +
      forcingBill (loss G i) (vectorForcing G i b) t + 2 * allowance :=
  vector_bill _ i b ht (fun s _ ↦ admitted_loss_nonneg E ω i s) hb


theorem admitted_gain_pos {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) :
    0 < (E.data.toPhysicalBrownianData.globalData ω).gain t :=
  E.admission.gain_positive _ fun _ _ ↦ abs_nonneg _

theorem admitted_forcing_norm {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ) (t : ℝ) :
    let G := E.data.toPhysicalBrownianData.globalData ω
    ‖vectorForcing G i b t‖ = G.gain t *
      |(1-G.data.β) * actualError G i t + G.data.β * G.x t i| * ‖presenceVector G b t‖ := by
  dsimp only
  rw [vectorForcing_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (admitted_gain_pos E ω t)]

theorem vector_approx_admitted {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
    {t allowance ℓ : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc 0 t, ‖vectorNoise (E.data.toPhysicalBrownianData.globalData ω) i b s‖ ≤
      allowance)
    (hf : ∀ s ∈ Icc 0 t, let G := E.data.toPhysicalBrownianData.globalData ω
      |(1 - G.data.β) * actualError G i s + G.data.β * G.x s i| * ‖presenceVector G b s‖ ≤
        G.data.β * G.x s i * ℓ) :
    let G := E.data.toPhysicalBrownianData.globalData ω
    ‖vector G i b t‖ ≤ doseRetention (loss G i) t * ‖vector G i b 0‖ +
      ℓ * (1 - doseRetention (loss G i) t) + 2 * allowance := by
  have hf' := forcingBill_le_loss ht (loss_integrable
    (E.data.toPhysicalBrownianData.globalData ω) i ht)
    (vectorForcing_integrable (E.data.toPhysicalBrownianData.globalData ω) i b ht) (ℓ := ℓ)
      (fun s hs ↦ ?_)
  · have hb' := vector_bill_admitted E ω i b ht hb
    dsimp only at *
    linarith
  · rw [admitted_forcing_norm]
    simpa only [loss, mul_assoc] using
      mul_le_mul_of_nonneg_left (hf s hs) (admitted_gain_pos E ω s).le

theorem vector_necessary_admitted {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
    {t allowance need : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc 0 t, ‖vectorNoise (E.data.toPhysicalBrownianData.globalData ω) i b s‖ ≤
      allowance)
    (hn : need ≤ ‖vector (E.data.toPhysicalBrownianData.globalData ω) i b t‖) :
    let G := E.data.toPhysicalBrownianData.globalData ω
    max 0 (need - doseRetention (loss G i) t * ‖vector G i b 0‖ - 2 * allowance) ≤
      forcingBill (loss G i) (vectorForcing G i b) t :=
  forcingBill_necessary ht hn (vector_bill_admitted E ω i b ht hb)

theorem admitted_gain_floor {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) :
    E.mind.gain 0 ≤ (E.data.toPhysicalBrownianData.globalData ω).gain t :=
  E.admission.gain_monotone (show 0 ≤ (0 : T → Fin n → ℝ) from le_rfl)
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)

theorem residence_dose_admitted {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    {t α : ℝ} (ht : 0 ≤ t) (hα : 0 < α) :
    let G := E.data.toPhysicalBrownianData.globalData ω
    E.mind.β * E.mind.gain 0 * α * awarenessResidence (fun s ↦ G.x s i) α t ≤
      ∫ s in (0 : ℝ)..t, loss G i s := by
  apply residence_dose_lower ht (loss_integrable _ i ht)
    ((continuous_apply _).comp (E.data.toPhysicalBrownianData.globalData ω).state.continuous)
    (fun s _ ↦ admitted_loss_nonneg E ω i s)
  intro s _ hs
  have hm := admitted_gain_floor E ω s
  have hm0 := E.admission.gain_positive 0 le_rfl
  have hx : 0 ≤ (E.data.toPhysicalBrownianData.globalData ω).x s i := hα.le.trans hs
  have h1 := mul_le_mul_of_nonneg_left hs (mul_nonneg E.admission.binding_positive.le hm0.le)
  change E.mind.β * E.mind.gain 0 * α ≤
    E.mind.β * E.mind.gain 0 * (E.data.toPhysicalBrownianData.globalData ω).x s i at h1
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm E.admission.binding_positive.le) hx
  change _ ≤ (E.data.toPhysicalBrownianData.globalData ω).gain s * (E.mind.β *
    (E.data.toPhysicalBrownianData.globalData ω).x s i)
  nlinarith

theorem residence_ceiling_admitted {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
    {t α allowance : ℝ} (ht : 0 ≤ t) (hα : 0 < α)
    (hb : ∀ s ∈ Icc 0 t, ‖vectorNoise (E.data.toPhysicalBrownianData.globalData ω) i b s‖ ≤
      allowance) :
    let G := E.data.toPhysicalBrownianData.globalData ω
    ‖vector G i b t‖ ≤
      Real.exp (-(E.mind.β * E.mind.gain 0 * α) * awarenessResidence (fun s ↦ G.x s i) α t) *
        ‖vector G i b 0‖ + forcingBill (loss G i) (vectorForcing G i b) t + 2 * allowance := by
  have hr := residence_dose_admitted E ω i ht hα
  have he := Real.exp_le_exp.mpr (neg_le_neg hr)
  have hm := mul_le_mul_of_nonneg_right he (norm_nonneg (vector
    (E.data.toPhysicalBrownianData.globalData ω) i b 0))
  have hu := vector_bill_admitted E ω i b ht hb
  dsimp only [doseRetention] at *
  simp only [neg_mul]
  linarith

theorem survival_conditions_admitted {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
    {t α allowance force need : ℝ} (ht : 0 ≤ t) (hα : 0 < α)
    (hb : ∀ s ∈ Icc 0 t, ‖vectorNoise (E.data.toPhysicalBrownianData.globalData ω) i b s‖ ≤
      allowance)
    (hf : forcingBill (loss (E.data.toPhysicalBrownianData.globalData ω) i)
      (vectorForcing (E.data.toPhysicalBrownianData.globalData ω) i b) t ≤ force)
    (hg : force + 2 * allowance < need) :
    let G := E.data.toPhysicalBrownianData.globalData ω
    let c := E.mind.β * E.mind.gain 0 * α
    let o := awarenessResidence (fun s ↦ G.x s i) α t
    let initial := ‖vector G i b 0‖
    (0 < initial → need ≤ ‖vector G i b t‖ →
      o ≤ Real.log (initial / (need - (force + 2 * allowance))) / c) ∧
    (0 < initial → Real.log (initial / (need - (force + 2 * allowance))) < 0 →
      ‖vector G i b t‖ < need) ∧
    (initial = 0 → ‖vector G i b t‖ < need) := by
  dsimp only
  have hc : 0 < E.mind.β * E.mind.gain 0 * α :=
    mul_pos (mul_pos E.admission.binding_positive (E.admission.gain_positive 0 le_rfl)) hα
  have hu := residence_ceiling_admitted E ω i b ht hα hb
  have hu' : ‖vector (E.data.toPhysicalBrownianData.globalData ω) i b t‖ ≤
      Real.exp (-(E.mind.β * E.mind.gain 0 * α) *
        awarenessResidence (fun s ↦ (E.data.toPhysicalBrownianData.globalData ω).x s i) α t) *
          ‖vector (E.data.toPhysicalBrownianData.globalData ω) i b 0‖ + (force + 2 *
            allowance) := by
    dsimp only at hu
    linarith
  refine ⟨fun hi hn ↦ retention_survival hc hi hg hn hu',
    fun hi hl ↦ retention_negative_log hc (awarenessResidence_nonneg _ α ht) hi hg hl hu', ?_⟩
  intro hi
  rw [hi] at hu'
  exact retention_zero_initial hg hu'

end
end MindFormal.ProjectedHistory
