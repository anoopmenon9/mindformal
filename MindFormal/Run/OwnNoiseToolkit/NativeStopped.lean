import MindFormal.Run.OwnNoiseToolkit.NativeIntegrands
import MindFormal.Tools.StoppedExponential
set_option linter.style.header false

/-!
Identification of a stopped original innovation with its constructed predictable
integral. Existing native levels and zero-energy locality remove the artificial
levels on one event before quantifying over time. No original loading cap enters.
-/

namespace MindFormal.StateExperiment
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- Uniqueness of the stopped original integral from its loading on the
original common filtration. L² is required only of the stopped loading. -/
theorem linearNoise_stopped_eq_integral_of_loading
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ)
    (f : J → Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (hf : ∀ᵐ ω ∂E.ground.μ, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon, ∀ j,
      f j (s, ω) = if (s : WithTop ℝ≥0) ≤ τ ω then
        ∑ c, a c * E.ownLoading ω s c j else 0) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t,
      stoppedProcess (E.linearNoise a) τ t ω =
        itoVecCont E.ground.brownian E.horizon f t ω := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  let g (k : ℕ) (j : J) :=
    restrictPred (stopSet τ) (measurableSet_stopSet hτ) (E.levelLinearRow a k j)
  let diff (k : ℕ) (j : J) := g k j - f j
  have hdiff (k : ℕ) : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon, ∀ j,
        diff k j (s, ω) = g k j (s, ω) - f j (s, ω) := by
    apply ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration)
      (T := E.horizon) (P := fun z ↦ ∀ j, diff k j z = g k j z - f j z)
    · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦
        (Lp.stronglyMeasurable (diff k j)).measurableSet_eq_fun
          ((Lp.stronglyMeasurable (g k j)).sub (Lp.stronglyMeasurable (f j)))
    · exact ae_all_iff.mpr fun j ↦ Lp.coeFn_sub _ _
  have hsplit (k : ℕ) : (fun j ↦ f j + diff k j) = g k := by
    funext j
    dsimp [diff]
    abel
  filter_upwards [E.ownPath_ae_level, hf,
    ae_all_iff.mpr fun k ↦ E.levelLinear_ident a k,
    ae_all_iff.mpr fun k ↦ itoVecCont_stopSet hB E.horizon (E.levelLinearRow a k) hτ,
    ae_all_iff.mpr fun k ↦ ae_restrictPred_time (E.levelLinearRow a k)
      (measurableSet_stopSet hτ),
    ae_all_iff.mpr hdiff,
    ae_all_iff.mpr fun k ↦ itoVecCont_add hB E.horizon f (diff k),
    ae_all_iff.mpr fun k ↦ itoVecCont_eq_zero_of_sqIntegral hB (diff k)]
      with ω ⟨k, hk⟩ hfω hl hstop hcut hd hadd hzero t
  obtain ⟨hpath, hloading⟩ := hl k hk
  have hz : sqIntegral E.horizon (fun z j ↦ diff k j z) ω = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hfω, hloading, hcut k, hd k] with s hs hl hc hd
    apply Finset.sum_eq_zero
    intro j _
    rw [hd j, hc j, hs j]
    by_cases h : (s : WithTop ℝ≥0) ≤ τ ω
    · rw [Set.indicator_of_mem (show (s, ω) ∈ stopSet τ from h), ite_eq_left h, hl j,
        sub_self]
      simp
    · rw [Set.indicator_of_notMem (show (s, ω) ∉ stopSet τ from h), ite_eq_right h,
        sub_self]
      simp
  have hzt := hzero k E.horizon le_rfl hz (min t E.horizon) (min_le_right _ _)
  rw [itoVecCont_min] at hzt
  calc
    stoppedProcess (E.linearNoise a) τ t ω =
        stoppedProcess (itoVecCont E.ground.brownian E.horizon (E.levelLinearRow a k))
          τ t ω := congrArg (fun x : ℝ ↦ x) (hpath _)
    _ = itoVecCont E.ground.brownian E.horizon (g k) t ω := (hstop k t).symm
    _ = itoVecCont E.ground.brownian E.horizon f t ω := by
      rw [← hsplit k, hadd k t, hzt, add_zero]

/-- The stopped row is constructed from the original representative and
its proved finite stopped energy, rather than supplied as a solution field. -/
def stoppedNativeRow (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ)
    (henergy : (∫⁻ ω, E.nativeStoppedEnergy a τ E.horizon ω ∂E.ground.μ) < ⊤)
    (j : J) : Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon) :=
  (E.stoppedNativeRep_memLp a hτ henergy j).toLp (E.stoppedNativeRep a τ j)

theorem stoppedNativeRow_native (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ)
    (henergy : (∫⁻ ω, E.nativeStoppedEnergy a τ E.horizon ω ∂E.ground.μ) < ⊤) :
    ∀ᵐ ω ∂E.ground.μ, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon, ∀ j,
      E.stoppedNativeRow a hτ henergy j (s, ω) =
        if (s : WithTop ℝ≥0) ≤ τ ω then ∑ c, a c * E.ownLoading ω s c j else 0 := by
  have := E.ground.probability
  have hcoe : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon, ∀ j,
        E.stoppedNativeRow a hτ henergy j (s, ω) = E.stoppedNativeRep a τ j (s, ω) := by
    apply ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration)
      (T := E.horizon) (P := fun z ↦ ∀ j,
        E.stoppedNativeRow a hτ henergy j z = E.stoppedNativeRep a τ j z)
    · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦
        (Lp.stronglyMeasurable (E.stoppedNativeRow a hτ henergy j)).measurableSet_eq_fun
          (E.stoppedNativeRep_measurable a hτ j)
    · exact ae_all_iff.mpr fun j ↦ (E.stoppedNativeRep_memLp a hτ henergy j).coeFn_toLp
  filter_upwards [hcoe, E.stoppedNativeRep_native a τ] with ω hc hn
  filter_upwards [hc, hn] with s hc hn j
  exact (hc j).trans (hn j)

/-- One full-measure event identifies the original stopped innovation at
every time, with correlated native energy and the original source family. -/
theorem linearNoise_stopped_eq_nativeIntegral
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ)
    (henergy : (∫⁻ ω, E.nativeStoppedEnergy a τ E.horizon ω ∂E.ground.μ) < ⊤) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t,
      stoppedProcess (E.linearNoise a) τ t ω =
        itoVecCont E.ground.brownian E.horizon (E.stoppedNativeRow a hτ henergy) t ω :=
  E.linearNoise_stopped_eq_integral_of_loading a hτ _
    (E.stoppedNativeRow_native a hτ henergy)

end
end MindFormal.StateExperiment
