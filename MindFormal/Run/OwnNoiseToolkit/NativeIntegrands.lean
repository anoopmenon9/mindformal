import MindFormal.Run.OwnLinearNoise
import MindFormal.Tools.ItoStopping
set_option linter.style.header false

/-!
Predictable representatives of the original native rows, constructed from the
existing levels. No bound on the untruncated loading is used. The representative
is identified along the original run on the experiment's working horizon.
-/

namespace MindFormal.StateExperiment
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- A predictable representative, before imposing any expected-energy condition. -/
def nativeRowRep (c : CoordinateIndex (Fin N) n T Λ) (j : J)
    (z : ℝ≥0 × Ω) : ℝ :=
  limUnder atTop (fun k ↦ E.levelRow k c j z)

theorem nativeRowRep_measurable (c : CoordinateIndex (Fin N) n T Λ) (j : J) :
    StronglyMeasurable[E.ground.filtration.predictable] (E.nativeRowRep c j) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
  exact StronglyMeasurable.limUnder (fun k ↦ Lp.stronglyMeasurable (E.levelRow k c j))

/-- Nonexplosion identifies the representative with the original state-,
input- and focus-dependent loading; no global moment or cap is needed. -/
theorem nativeRowRep_native (c : CoordinateIndex (Fin N) n T Λ) (j : J) :
    ∀ᵐ ω ∂E.ground.μ, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
      E.nativeRowRep c j (s, ω) = E.ownLoading ω s c j := by
  filter_upwards [E.levelRow_own_ae c j, E.eventually_level_survives] with ω hr hsurv
  obtain ⟨k, hk⟩ := eventually_atTop.mp hsurv
  have ha : ∀ m, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
      k ≤ m → E.levelRow m c j (s, ω) = E.ownLoading ω s c j := by
    intro m
    by_cases hm : k ≤ m
    · exact (hr m (hk m hm)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hm h).elim
  filter_upwards [ae_all_iff.mpr ha] with s hs
  exact limUnder_eq_of_eventually_eq (eventually_atTop.2 ⟨k, hs⟩)

/-- Combine correlated state rows before squaring or imposing energy bounds. -/
def nativeLinearRep (a : CoordinateIndex (Fin N) n T Λ → ℝ) (j : J)
    (z : ℝ≥0 × Ω) : ℝ :=
  ∑ c, a c * E.nativeRowRep c j z

theorem nativeLinearRep_measurable (a : CoordinateIndex (Fin N) n T Λ → ℝ) (j : J) :
    StronglyMeasurable[E.ground.filtration.predictable] (E.nativeLinearRep a j) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
  convert (Finset.stronglyMeasurable_sum Finset.univ fun c _ ↦
    (stronglyMeasurable_const (b := a c)).mul (E.nativeRowRep_measurable c j)) using 1
  ext z
  simp only [nativeLinearRep, Finset.sum_apply, Pi.mul_apply]

theorem nativeLinearRep_native (a : CoordinateIndex (Fin N) n T Λ → ℝ) :
    ∀ᵐ ω ∂E.ground.μ, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon, ∀ j,
      E.nativeLinearRep a j (s, ω) = ∑ c, a c * E.ownLoading ω s c j := by
  filter_upwards [ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun j ↦
    E.nativeRowRep_native c j] with ω hω
  filter_upwards [ae_all_iff.mpr fun c ↦ ae_all_iff.mpr (hω c)] with s hs j
  exact Finset.sum_congr rfl fun c _ ↦ congrArg (fun x : ℝ ↦ a c * x) (hs c j)

/-- Cut the representative at a native stopping time, including its endpoint. -/
def stoppedNativeRep (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (τ : Ω → WithTop ℝ≥0) (j : J) : ℝ≥0 × Ω → ℝ :=
  (stopSet τ).indicator (E.nativeLinearRep a j)

theorem stoppedNativeRep_measurable (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ) (j : J) :
    StronglyMeasurable[E.ground.filtration.predictable] (E.stoppedNativeRep a τ j) :=
  (E.nativeLinearRep_measurable a j).indicator (measurableSet_stopSet hτ)

theorem stoppedNativeRep_native (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon, ∀ j,
      E.stoppedNativeRep a τ j (s, ω) =
        if (s : WithTop ℝ≥0) ≤ τ ω then ∑ c, a c * E.ownLoading ω s c j else 0 := by
  filter_upwards [E.nativeLinearRep_native a] with ω hω
  filter_upwards [hω] with s hs j
  by_cases h : (s : WithTop ℝ≥0) ≤ τ ω
  · simp only [stoppedNativeRep, Set.indicator_of_mem (show (s, ω) ∈ stopSet τ from h),
      ite_eq_left h, hs j]
  · simp only [stoppedNativeRep, Set.indicator_of_notMem
      (show (s, ω) ∉ stopSet τ from h), ite_eq_right h]

/-- Original accumulated energy: correlated coordinate contributions are
summed before the square, including for a relation contrast. -/
def nativeStoppedEnergy (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  sqIntegral H (fun z j ↦ if (z.1 : WithTop ℝ≥0) ≤ τ z.2 then
    ∑ c, a c * E.ownLoading z.2 z.1 c j else 0) ω

theorem stoppedNativeRep_energy (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ,
      sqIntegral E.horizon (fun z j ↦ E.stoppedNativeRep a τ j z) ω =
        E.nativeStoppedEnergy a τ E.horizon ω := by
  filter_upwards [E.stoppedNativeRep_native a τ] with ω hω
  apply lintegral_congr_ae
  filter_upwards [hω] with s hs
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun x : ℝ ↦ ‖x‖ₑ ^ 2) (hs j)

/-- Expected stopped energy yields predictable L² membership. This lemma's
energy premise is discharged by the energy controller, not imposed on the
unbounded original row. -/
theorem stoppedNativeRep_memLp (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ)
    (henergy : (∫⁻ ω, E.nativeStoppedEnergy a τ E.horizon ω ∂E.ground.μ) < ⊤)
    (j : J) :
    MemLp (E.stoppedNativeRep a τ j) 2
      (predMeasure E.ground.filtration E.ground.μ E.horizon) := by
  have := E.ground.probability
  have hs := E.stoppedNativeRep_measurable a hτ j
  change eLpNorm (E.stoppedNativeRep a τ j) 2
    (predMeasure E.ground.filtration E.ground.μ E.horizon) < ⊤
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hs.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have heq : (∫⁻ z, ‖E.stoppedNativeRep a τ j z‖ₑ ^ 2
      ∂predMeasure E.ground.filtration E.ground.μ E.horizon) =
      ∫⁻ ω, ∫⁻ s, ‖E.stoppedNativeRep a τ j (s, ω)‖ₑ ^ 2
        ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon ∂E.ground.μ := by
    have hpred : Measurable[E.ground.filtration.predictable]
        (fun z ↦ ‖E.stoppedNativeRep a τ j z‖ₑ ^ 2) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
      exact hs.measurable.enorm.pow_const 2
    rw [predMeasure, lintegral_trim E.ground.filtration.predictable_le_prod hpred]
    exact lintegral_prod_symm _
      (hpred.mono E.ground.filtration.predictable_le_prod le_rfl).aemeasurable
  rw [heq]
  apply lt_of_le_of_lt _ henergy
  rw [← lintegral_congr_ae (E.stoppedNativeRep_energy a τ)]
  apply lintegral_mono
  intro ω
  apply lintegral_mono
  intro s
  exact Finset.single_le_sum
    (f := fun i ↦ ‖E.stoppedNativeRep a τ i (s, ω)‖ₑ ^ 2)
    (fun _ _ ↦ bot_le) (Finset.mem_univ j)

/-- A deterministic level bound on the stopped energy proves the L²
obligation without any expected-energy premise on the original process. -/
theorem stoppedNativeRep_memLp_of_energy_le (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ) {Q : ℝ}
    (hQ : ∀ᵐ ω ∂E.ground.μ, E.nativeStoppedEnergy a τ E.horizon ω ≤ ENNReal.ofReal Q)
    (j : J) :
    MemLp (E.stoppedNativeRep a τ j) 2
      (predMeasure E.ground.filtration E.ground.μ E.horizon) := by
  have := E.ground.probability
  apply E.stoppedNativeRep_memLp a hτ _ j
  apply lt_of_le_of_lt (lintegral_mono_ae hQ)
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

end
end MindFormal.StateExperiment
