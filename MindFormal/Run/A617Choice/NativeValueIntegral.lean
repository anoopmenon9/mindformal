import MindFormal.Run.A617Choice.ForwardIntegral
import MindFormal.Run.A617Choice.Variation
import MindFormal.Tools.GroupsWorld.RowLinearity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration OwnNoiseToolkit
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def extendedValueLoss {N n : ℕ} {V Λ : Type*} [Fintype Λ]
    (d : MindDriftData (Fin N) n V Λ) (i : Fin N) (b : Fin n) (v : V)
    (s : MindState (Fin N) n V Λ) : ℝ :=
  d.η b * ((extendMindData d).presence (mindTrace s i) *
    ((extendMindData d).presence (mindTrace s i) / d.τ v -
      assembledPresenceRate (extendMindData d) s i))

theorem extendedValueLoss_continuous {N n : ℕ} {V Λ : Type*}
    [Fintype V] [Fintype Λ] (d : MindDriftData (Fin N) n V Λ)
    (hd : PhysicalCoefficientRegularity d) (i : Fin N) (b : Fin n) (v : V) :
    Continuous (extendedValueLoss d i b v) := by
  have hr := extendMindData_regular d hd
  have htr : Continuous (fun s : MindState (Fin N) n V Λ ↦ mindTrace s i) := by
    unfold mindTrace
    fun_prop
  have hp := hr.presence.continuous.comp htr
  have hdc := hr.derivative.continuous.comp htr
  have hrate : Continuous (fun s : MindState (Fin N) n V Λ ↦
      assembledPresenceRate (extendMindData d) s i) := by
    apply continuous_finsetSum
    intro l _
    exact (((continuous_apply l).comp hdc).mul continuous_const).mul
      (by unfold mindActivity mindTrace; fun_prop)
  exact continuous_const.mul (hp.mul ((hp.div_const _).sub hrate))

theorem extendedValueLoss_eq {N n : ℕ} {V Λ : Type*} [Fintype Λ]
    (d : MindDriftData (Fin N) n V Λ) (i : Fin N) (b : Fin n) (v : V)
    (s : MindState (Fin N) n V Λ) (hs : ∀ j, 0 ≤ mindTrace s j) :
    extendedValueLoss d i b v s =
      d.η b * (d.presence (mindTrace s i) *
        (d.presence (mindTrace s i) / d.τ v - assembledPresenceRate d s i)) := by
  have ht (j : Fin N) : positiveVector (mindTrace s j) = mindTrace s j :=
    positiveVector_properties.2.2.2 _ (hs j)
  simp only [extendedValueLoss, assembledPresenceRate, extendMindData,
    Function.comp_apply, ht]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The extension only supplies an everywhere regular version. On every
physical sample it is the actual endogenous III loss, at all times. -/
def valueForwardLoss (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (H : ℝ≥0) : ForwardLoss ℱ H where
  coefficient := fun s ω ↦ extendedValueLoss (E.observed.member a).drift i b v
    (E.observed.path a s.toNNReal ω)
  progressive := by
    have hc := extendedValueLoss_continuous (E.observed.member a).drift
      (E.admitted a).physical_regular i b v
    have hs := (E.observed.adapted a).isStronglyProgressive_of_continuous
      (E.observed.continuous a)
    intro H
    have hp := hc.comp_stronglyMeasurable (hs H)
    simpa only [Real.toNNReal_coe] using hp
  integrable := fun ω ↦ ((extendedValueLoss_continuous (E.observed.member a).drift
    (E.admitted a).physical_regular i b v).comp
      ((E.observed.continuous a ω).comp continuous_real_toNNReal)).intervalIntegrable _ _

omit [Fintype J] in
theorem valueForwardLoss_native (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a) :
    ∀ᵐ ω ∂μ, ∀ H s, (valueForwardLoss E a i b v H).coefficient s ω =
      valueLoss E a i b v ω s := by
  filter_upwards [E.observed.physical] with ω hp H s
  exact extendedValueLoss_eq _ i b v _ (hp a s.toNNReal).2

def valueForwardIntegral (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (valueForwardLoss E a i b v k).integral (B := B)
    ((E.equations.window k).rows a (.inr (.inr (.inl (i, b, v))))) t ω

theorem valueForwardIntegral_parts (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ k →
      valueForwardIntegral E a i b v k t ω =
        Real.exp (∫ s in (0 : ℝ)..(t : ℝ), valueLoss E a i b v ω s) *
          GivenCompleteHistory.innovation E k a (.inr (.inr (.inl (i, b, v)))) ω t -
        ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (∫ u in (0 : ℝ)..s, valueLoss E a i b v ω u) *
            valueLoss E a i b v ω s *
              GivenCompleteHistory.innovation E k a (.inr (.inr (.inl (i, b, v)))) ω s := by
  filter_upwards [valueForwardLoss_native E a i b v,
    ae_all_iff.mpr fun k : ℕ ↦ (valueForwardLoss E a i b v k).integral_parts hB
      ((E.equations.window k).rows a (.inr (.inr (.inl (i, b, v))))),
    ae_all_iff.mpr fun k : ℕ ↦ rowCont_finite hB k
      ((E.equations.window k).rows a (.inr (.inr (.inl (i, b, v)))))]
    with ω hl hi hn k t ht
  have he : (fun s ↦ (valueForwardLoss E a i b v k).coefficient s ω) =
      valueLoss E a i b v ω := funext (hl k)
  have hh := hi k t ht
  simp_rw [he] at hh
  change valueForwardIntegral E a i b v k t ω = _ at hh
  rw [hh]
  simp only [integratedLossFactor, integratedLoss, GivenCompleteHistory.innovation]
  rw [Real.toNNReal_coe, hn k t]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [hn k s.toNNReal, hl k s]
  ring

theorem native_value_integrating_factor (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (identity : ∀ δ, (E.observed.member a).response δ b = δ b) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ (E.equations.window k).time ω →
      valueCurve E a i b v ω t =
        Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), valueLoss E a i b v ω s) *
          (valueCurve E a i b v ω 0 +
            (∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (∫ u in (0 : ℝ)..s, valueLoss E a i b v ω u) *
                valueForce E a i b v ω s) + valueForwardIntegral E a i b v k t ω) := by
  filter_upwards [native_value_variation E boundary a i b v identity,
    valueForwardIntegral_parts E a i b v, valueForwardLoss_native E a i b v,
    GivenCompleteHistory.coordinate_dynamics E] with ω hv hn hl hd k t ht
  have htk : t ≤ (k : ℝ≥0) := ht.trans ((E.equations.window k).time_le ω)
  have hμ : IntervalIntegrable (valueLoss E a i b v ω) volume 0 (t : ℝ) := by
    have he : valueLoss E a i b v ω =
        fun s ↦ (valueForwardLoss E a i b v t).coefficient s ω := (funext (hl t)).symm
    rw [he]
    exact (valueForwardLoss E a i b v t).integrable ω
  have hw : Continuous (valueCurve E a i b v ω) := by
    change Continuous (fun s : ℝ ↦ E.observed.path a s.toNNReal ω
      (.inr (.inr (.inl (i, b, v)))))
    exact (continuous_apply _).comp ((E.observed.continuous a ω).comp continuous_real_toNNReal)
  have hf : IntervalIntegrable (valueForce E a i b v ω) volume 0 (t : ℝ) := by
    have hi := ((hd k a t ht (.inr (.inr (.inl (i, b, v))))).1).add
      (hμ.mul_continuousOn hw.continuousOn)
    convert hi using 1
    funext s
    have hh := value_drift_split E a i b v identity ω s
    linarith
  have hh := hv k t ht hμ hf
  rw [ ← hn k t htk] at hh
  exact hh

end
end MindFormal.A617Choice
