import MindFormal.Run.OwnNoiseToolkit.NativeEnergy
set_option linter.style.header false

/-! Continuous adapted integrating factors and variation controllers for
merely integrable progressive loss. All bounds remain local to a working
horizon; no derivative continuity or expected loss is assumed. -/
namespace MindFormal.OwnNoiseToolkit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

def lossFactor (H : ℝ≥0) (loss : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  integratedLossFactor (fun s ↦ loss s ω) (min t H)

omit [MeasurableSpace Ω] in
theorem runInt_eq_integratedLoss (loss : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runInt (fun s : ℝ≥0 ↦ loss s) t ω = integratedLoss (fun s ↦ loss s ω) t := by
  rw [runInt, setIntegral_Ioc_timeMeasure]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le t.coe_nonneg] at hx
  change loss (x.toNNReal : ℝ) ω = loss x ω
  rw [Real.toNNReal_of_nonneg hx.1]
  rfl

theorem lossFactor_adapted (H : ℝ≥0) (loss : ℝ → Ω → ℝ)
    (hloss : Progressive ℱ (fun t : ℝ≥0 ↦ loss t)) :
    StronglyAdapted ℱ (lossFactor H loss) := by
  have hi := stronglyAdapted_runInt hloss
  intro t
  have hm := (hi (min t H)).mono (ℱ.mono (min_le_left _ _))
  have he : lossFactor H loss t = fun ω ↦ Real.exp (runInt (fun s : ℝ≥0 ↦ loss s) (min t H) ω) := by
    funext ω
    rw [runInt_eq_integratedLoss]
    rfl
  rw [he]
  exact Real.continuous_exp.comp_stronglyMeasurable hm

omit [MeasurableSpace Ω] in
theorem lossFactor_continuous (H : ℝ≥0) (loss : ℝ → Ω → ℝ)
    (hi : ∀ ω, IntervalIntegrable (fun t ↦ loss t ω) volume 0 H) (ω : Ω) :
    Continuous (fun t ↦ lossFactor H loss t ω) := by
  have hr := (regularity_of_absolutelyContinuous H _ (integratedLossFactor_ac H _ (hi ω))).1
  exact hr.comp_continuous (continuous_id.min continuous_const)
    (fun _ ↦ ⟨bot_le, min_le_right _ _⟩)

theorem lossFactor_predictable (H : ℝ≥0) (loss : ℝ → Ω → ℝ)
    (hloss : Progressive ℱ (fun t : ℝ≥0 ↦ loss t))
    (hi : ∀ ω, IntervalIntegrable (fun t ↦ loss t ω) volume 0 H) :
    IsStronglyPredictable ℱ (lossFactor H loss) :=
  (lossFactor_adapted H loss hloss).isStronglyPredictable_of_leftContinuous
    (fun ω _ ↦ (lossFactor_continuous H loss hi ω).continuousWithinAt)

omit [MeasurableSpace Ω] in
theorem lossFactor_zero (H : ℝ≥0) (loss : ℝ → Ω → ℝ) (ω : Ω) :
    lossFactor H loss 0 ω = 1 := by
  simp [lossFactor, integratedLossFactor, integratedLoss]

omit [MeasurableSpace Ω] in
theorem lossFactor_pos (H : ℝ≥0) (loss : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < lossFactor H loss t ω := Real.exp_pos _

omit [MeasurableSpace Ω] in
theorem lossFactor_boundedVariation (H : ℝ≥0) (loss : ℝ → Ω → ℝ)
    (hi : ∀ ω, IntervalIntegrable (fun t ↦ loss t ω) volume 0 H) (ω : Ω) :
    BoundedVariationOn (fun t ↦ lossFactor H loss t ω) univ := by
  have hv := (integratedLossFactor_ac H (fun s ↦ loss s ω) (hi ω)).boundedVariationOn
  change eVariationOn (fun t : ℝ≥0 ↦
    integratedLossFactor (fun s ↦ loss s ω) (min (t : ℝ) H)) univ ≠ ⊤
  apply ne_top_of_le_ne_top hv
  exact eVariationOn.comp_le_of_monotoneOn (integratedLossFactor (fun s ↦ loss s ω))
    (fun t : ℝ≥0 ↦ min (t : ℝ) H)
    (fun _ _ _ _ h ↦ min_le_min_right _ (show (_ : ℝ) ≤ _ from h))
    (fun t _ ↦ by
      rw [uIcc_of_le H.coe_nonneg]
      exact ⟨le_min t.coe_nonneg H.coe_nonneg, min_le_right _ _⟩)

def factorVariation (H : ℝ≥0) (loss : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  runInt (fun s ω ↦ |loss s ω| * lossFactor H loss s ω) (min t H) ω

omit [MeasurableSpace Ω] in
theorem factorVariation_density_integrable (H : ℝ≥0) (loss : ℝ → Ω → ℝ)
    (hi : ∀ ω, IntervalIntegrable (fun t ↦ loss t ω) volume 0 H) (ω : Ω) :
    IntegrableOn (fun s : ℝ≥0 ↦ |loss s ω| * lossFactor H loss s ω)
      (Ioc 0 H) MathFin.ItoIntegralL2.timeMeasure := by
  have hw := (integratedLossFactor_ac H (fun s ↦ loss s ω) (hi ω)).continuousOn
  have h := integrableOn_nnreal_of_intervalIntegrable H
    (fun s ↦ |loss s ω| * integratedLossFactor (fun t ↦ loss t ω) s)
    ((hi ω).abs.mul_continuousOn hw)
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [lossFactor, min_eq_left (show (s : ℝ) ≤ H from hs.2)]

theorem factorVariation_adapted (H : ℝ≥0) (loss : ℝ → Ω → ℝ)
    (hloss : Progressive ℱ (fun t : ℝ≥0 ↦ loss t))
    (hi : ∀ ω, IntervalIntegrable (fun t ↦ loss t ω) volume 0 H) :
    StronglyAdapted ℱ (factorVariation H loss) := by
  have hw := (lossFactor_predictable H loss hloss hi).isStronglyProgressive
  have hd : Progressive ℱ (fun s ω ↦ |loss s ω| * lossFactor H loss s ω) := by
    intro t
    have hl := hloss t
    have hf := hw t
    let : MeasurableSpace Ω := ℱ t
    exact (continuous_abs.comp_stronglyMeasurable hl).mul hf
  have ha := stronglyAdapted_runInt hd
  intro t
  exact (ha (min t H)).mono (ℱ.mono (min_le_left _ _))

omit [MeasurableSpace Ω] in
theorem factorVariation_continuous (H : ℝ≥0) (loss : ℝ → Ω → ℝ)
    (hi : ∀ ω, IntervalIntegrable (fun t ↦ loss t ω) volume 0 H) (ω : Ω) :
    Continuous (fun t ↦ factorVariation H loss t ω) :=
  continuous_runInt_clamp H _ ω (factorVariation_density_integrable H loss hi ω)

omit [MeasurableSpace Ω] in
theorem factorVariation_zero (H : ℝ≥0) (loss : ℝ → Ω → ℝ) (ω : Ω) :
    factorVariation H loss 0 ω = 0 := by simp [factorVariation, runInt]

end
end MindFormal.OwnNoiseToolkit
