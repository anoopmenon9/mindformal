import MindFormal.Run.A617Choice.NativeValueIntegral
import MindFormal.Tools.A617Choice.Incidence

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_presence_continuous : ∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)),
    Continuous (fun s : ℝ ↦ presence E a i s.toNNReal ω) := by
  filter_upwards [E.observed.physical] with ω hp a i
  have htr : Continuous (fun s : ℝ ↦ mindTrace (E.observed.path a s.toNNReal ω) i) := by
    unfold mindTrace
    exact continuous_pi fun l ↦ (continuous_apply _).comp
      ((E.observed.continuous a ω).comp continuous_real_toNNReal)
  have hc := (extendMindData_regular (E.observed.member a).drift
    (E.admitted a).physical_regular).presence.continuous.comp htr
  convert hc using 1
  funext s
  change _ = (E.observed.member a).drift.presence
    (positiveVector (mindTrace (E.observed.path a s.toNNReal ω) i))
  rw [positiveVector_properties.2.2.2 _ ((hp a s.toNNReal).2 i)]
  rfl

def eventWeight (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (ω : Ω) (s : ℝ) : ℝ :=
  Real.exp (∫ u in (0 : ℝ)..s, valueLoss E a i b v ω u) *
    presence E a i s.toNNReal ω

theorem native_finite_incidence (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, ∀ event : ℝ → ℝ, Measurable event →
      (∀ s ∈ Icc (0 : ℝ) t, event s ∈ Icc (0 : ℝ) 1) →
      0 < (∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s) →
      ((∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s * event s) /
        (∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s)) ∈ Icc (0 : ℝ) 1 ∧
      ∀ d₀ d₁ : ℝ,
        (∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s * (d₀ + d₁ * event s)) =
          (∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s) *
            (d₀ + d₁ * ((∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s * event s) /
              (∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s))) := by
  filter_upwards [native_presence_continuous E, E.observed.physical,
    valueForwardLoss_native E a i b v] with ω hc hp hl t event he hb hden
  have hμ : IntervalIntegrable (valueLoss E a i b v ω) volume 0 (t : ℝ) := by
    rw [show valueLoss E a i b v ω =
      (fun s ↦ (valueForwardLoss E a i b v t).coefficient s ω) from (funext (hl t)).symm]
    exact (valueForwardLoss E a i b v t).integrable ω
  have hi := hμ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hwc : ContinuousOn (eventWeight E a i b v ω) (uIcc (0 : ℝ) t) :=
    (Real.continuous_exp.comp_continuousOn hi.continuousOn).mul (hc a i).continuousOn
  have hw : IntervalIntegrable (eventWeight E a i b v ω) volume 0 (t : ℝ) :=
    hwc.intervalIntegrable
  have hw0 (s : ℝ) : 0 ≤ eventWeight E a i b v ω s :=
    mul_nonneg (Real.exp_pos _).le ((E.admitted a).presence_nonnegative _ ((hp a s.toNNReal).2 i))
  have hwe : IntervalIntegrable (fun s ↦ eventWeight E a i b v ω s * event s) volume 0 (t : ℝ) := by
    have hm : AEStronglyMeasurable (fun s ↦ eventWeight E a i b v ω s * event s)
        (volume.restrict (uIoc (0 : ℝ) t)) := by
      rw [uIoc_of_le t.coe_nonneg]
      exact hw.aestronglyMeasurable.mul he.aestronglyMeasurable.restrict
    apply hw.mono_fun hm
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    have hs' : s ∈ Icc (0 : ℝ) t := by
      rw [uIoc_of_le t.coe_nonneg] at hs
      exact ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 s),
      abs_of_nonneg (hb s hs').1]
    exact mul_le_of_le_one_right (hw0 s) (hb s hs').2
  exact finite_event_coefficient t.coe_nonneg _ _ hw hwe (fun s _ ↦ hw0 s) hb hden

theorem separate_learning_kernels (a : A) (i : Fin (N a)) (v : V a)
    (ω : Ω) (t : ℝ) (b : Fin (n a)) :
    Real.exp (∫ s in (0 : ℝ)..t, valueLoss E a i b v ω s) =
      Real.exp ((E.observed.member a).η b *
        ∫ s in (0 : ℝ)..t, retention E a i v s.toNNReal ω) := by
  unfold valueLoss
  rw [intervalIntegral.integral_const_mul]

end
end MindFormal.A617Choice
