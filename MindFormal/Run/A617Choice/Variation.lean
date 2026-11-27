import MindFormal.Run.A617Choice.Encounter
import MindFormal.Run.GivenCompleteHistory.Native
import MindFormal.Run.WritingVariation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def valueCurve (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (ω : Ω) (s : ℝ) : ℝ := mindValue (E.observed.path a s.toNNReal ω) i b v

def valueLoss (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (ω : Ω) (s : ℝ) : ℝ :=
  (E.observed.member a).η b * retention E a i v s.toNNReal ω

def valueForce (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (ω : Ω) (s : ℝ) : ℝ :=
  (E.observed.member a).η b * presence E a i s.toNNReal ω *
    ((E.observed.member a).drift.reward (E.observed.input s.toNNReal ω a) b +
      otherContent E a i b v s.toNNReal ω)

theorem value_drift_split (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (identity : ∀ δ, (E.observed.member a).response δ b = δ b)
    (ω : Ω) (s : ℝ) :
    GivenCompleteHistory.writer E a ω s.toNNReal (.inr (.inr (.inl (i, b, v)))) =
      valueForce E a i b v ω s - valueLoss E a i b v ω s * valueCurve E a i b v ω s := by
  have hh := residual_split E a i b v s.toNNReal ω
  change presence E a i s.toNNReal ω * (E.observed.member a).η b *
    (E.observed.member a).response
      (assembledResidual (E.observed.member a).drift
        (E.observed.input s.toNNReal ω a) (E.observed.path a s.toNNReal ω) v) b = _
  rw [identity]
  unfold valueForce valueLoss valueCurve
  linear_combination (E.observed.member a).η b * hh

/-- This identity retains the actual original stopped innovation. The
next module identifies its forward-factor term with localized adapted
Itô integrals, rather than declaring an arbitrary driver to be the noise. -/
theorem native_value_variation (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (identity : ∀ δ, (E.observed.member a).response δ b = δ b) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ (E.equations.window k).time ω →
      IntervalIntegrable (valueLoss E a i b v ω) volume 0 t →
      IntervalIntegrable (valueForce E a i b v ω) volume 0 t →
      valueCurve E a i b v ω t =
        Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), valueLoss E a i b v ω s) *
          (valueCurve E a i b v ω 0 +
            (∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (∫ u in (0 : ℝ)..s, valueLoss E a i b v ω u) *
                valueForce E a i b v ω s) +
            (Real.exp (∫ s in (0 : ℝ)..(t : ℝ), valueLoss E a i b v ω s) *
                GivenCompleteHistory.innovation E k a (.inr (.inr (.inl (i, b, v)))) ω t -
              ∫ s in (0 : ℝ)..(t : ℝ),
                Real.exp (∫ u in (0 : ℝ)..s, valueLoss E a i b v ω u) *
                  valueLoss E a i b v ω s *
                  GivenCompleteHistory.innovation E k a (.inr (.inr (.inl (i, b, v)))) ω s)) := by
  filter_upwards [GivenCompleteHistory.coordinate_dynamics E,
    GivenCompleteHistory.innovation_continuous E,
    A617Market.push_absent E a (.inr (.inr (.inl (i, b, v))))
      (boundary.value_lower a i b v) (boundary.value_upper a i b v)]
    with ω he hc hp k t ht hl hf
  have hw : Continuous (valueCurve E a i b v ω) := by
    change Continuous (fun s : ℝ ↦
      E.observed.path a s.toNNReal ω (.inr (.inr (.inl (i, b, v)))))
    exact (continuous_apply _).comp
      ((E.observed.continuous a ω).comp continuous_real_toNNReal)
  apply linear_variation t.coe_nonneg _ _ _ _ hl hf hw (hc k a _)
  intro s hs
  have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hh := (he k a t ht (.inr (.inr (.inl (i, b, v))))).2 s.toNNReal hst
  rw [hp s.toNNReal, add_zero, Real.coe_toNNReal _ hs.1] at hh
  change valueCurve E a i b v ω s = valueCurve E a i b v ω 0 + _ + _
  have hw' : valueCurve E a i b v ω s = valueCurve E a i b v ω 0 +
      (∫ u in (0 : ℝ)..s,
        GivenCompleteHistory.writer E a ω u.toNNReal (.inr (.inr (.inl (i, b, v))))) +
      GivenCompleteHistory.innovation E k a (.inr (.inr (.inl (i, b, v)))) ω s := by
    simpa only [valueCurve, mindValue, Real.toNNReal_zero] using hh
  rw [hw']
  congr 2
  apply intervalIntegral.integral_congr
  intro u _
  exact value_drift_split E a i b v identity ω u

end
end MindFormal.A617Choice
