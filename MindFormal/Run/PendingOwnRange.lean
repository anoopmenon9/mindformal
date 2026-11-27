import MindFormal.Run.StoppedOwnAllowance
import MindFormal.Tools.CenteredStop
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- The original state, centered at its attained cut, has an adapted range
exit. The next act can be included in the stop independently of this exit. -/
theorem isStoppingTime_centeredOwnExit {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration τ) (R : ℝ≥0) :
    IsStoppingTime E.ground.filtration
      (exitTime (fun t ω ↦ ((E.supportHistory ω).path t).val-
        stoppedProcess (fun t ω ↦ ((E.supportHistory ω).path t).val) τ t ω) R) := by
  apply centered_exit_stopping _ _ hτ R
  · intro t
    exact (measurable_subtype_coe.comp
      ((physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t)).stronglyMeasurable
  · intro ω
    exact continuous_subtype_val.comp (E.supportHistory ω).path.continuous

/-- Conditional row allowances through the next pending stop. Coefficient
tests use the actual received input and pulse, at arbitrary physical states
inside the attained state's range. They do not quantify over unrelated
chronological histories and do not extend beyond the pending stop. -/
theorem pendingOwnRange_event {D : Type*} [Fintype D]
    (row : D → CoordinateIndex (Fin N) n T Λ)
    {τ κ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ)
    (hκ : IsStoppingTime E.ground.filtration κ)
    (p : Ω → ℝ≥0) (h R : ℝ≥0) (hh : 0 < h) (hR : 0 < R)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (B : Set Ω) (hp : ∀ ω ∈ B, τ ω=p ω)
    (d G : D → ℝ) (hd : ∀ i, 0 < d i)
    (hcap : ∀ ω ∈ B, ∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
      τ ω < s → (s : WithTop ℝ≥0) ≤ τ ω+h → (s : WithTop ℝ≥0) ≤ κ ω →
      ∀ x : PhysicalState N n T Λ,
      ‖x.val-((E.supportHistory ω).path (p ω)).val‖ ≤ R → ∀ i,
      ∑ j, (E.mind.amplitude
        (x.val,(E.supportHistory ω).input s,(E.supportHistory ω).pulse s) (row i) j)^2 ≤ (G i)^2) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ A ∧
      E.ground.μ.real A-(∑ i,conditionalRowPrice (d i) (G i) h)*E.ground.μ.real A ≤
        E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (ω ∈ B → ∀ t ≤ E.horizon, p ω ≤ t → t ≤ p ω+h →
          (t : WithTop ℝ≥0) ≤ κ ω →
          (∀ s ∈ Icc (p ω) t,
            ‖((E.supportHistory ω).path s).val-((E.supportHistory ω).path (p ω)).val‖ < R) →
          ∀ i, |(E.supportHistory ω).driver t (row i)-
            (E.supportHistory ω).driver (p ω) (row i)| < d i) := by
  let X := fun t ω ↦ ((E.supportHistory ω).path t).val
  let ζ := exitTime (fun t ω ↦ X t ω-stoppedProcess X τ t ω) R
  let σ := fun ω ↦ min (κ ω) (ζ ω)
  have hc (ω) : Continuous fun t ↦ X t ω :=
    continuous_subtype_val.comp (E.supportHistory ω).path.continuous
  have hζ : IsStoppingTime E.ground.filtration ζ := E.isStoppingTime_centeredOwnExit hτ R
  have hσ : IsStoppingTime E.ground.filtration σ := hκ.min hζ
  obtain ⟨good,hm,ha,hpμ,hg⟩ := E.stoppedOwnAllowance_event row hτ hσ h hh hA d G hd
  refine ⟨good,hm,ha,hpμ,fun ω hω ↦ ⟨(hg ω hω).1,?_⟩⟩
  intro hB t ht hpt hth htκ hin i
  have hload : ∀ᵐ s : ℝ≥0 ∂timeMeasure.restrict (Ioc 0 E.horizon),
      τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω+h ∧ (s : WithTop ℝ≥0) ≤ σ ω →
        ∑ j,(E.ownLoading ω s (row i) j)^2 ≤ (G i)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs htime
    have hsζ : (s : WithTop ℝ≥0) ≤ ζ ω := (le_min_iff.mp htime.2.2).2
    have hz := norm_le_of_le_exitTime
      ((hc ω).sub (continuous_stopped_path X τ ω (hc ω))) hs.1 hsζ
    rw [stoppedProcess_eq_of_ge htime.1.le,hp ω hB] at hz
    have he := hcap ω hB s hs htime.1 htime.2.1 (le_min_iff.mp htime.2.2).1
      ((E.supportHistory ω).path s) hz i
    simpa only [ownLoading,PhysicalGlobalData.state,PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk,Real.toNNReal_coe] using he
  have htζ : (t : WithTop ℝ≥0) < ζ ω :=
    centered_exit_after (hp ω hB) hR (hc ω) hin
  have htσ : (t : WithTop ℝ≥0) ≤ σ ω := le_min htκ htζ.le
  have hpσ : (p ω : WithTop ℝ≥0) ≤ σ ω := (WithTop.coe_le_coe.mpr hpt).trans htσ
  have hn := (hg ω hω).2 i hload t ht
  rw [stoppedProcess_eq_of_le (τ := fun ω ↦ τ ω+(h : WithTop ℝ≥0)) (ω := ω)
      (by rw [hp ω hB,← WithTop.coe_add]; exact_mod_cast hth),
    stoppedProcess_eq_of_ge (τ := τ) (ω := ω)
      (by rw [hp ω hB]; exact_mod_cast hpt),hp ω hB] at hn
  change |stoppedProcess (fun t ω ↦ E.ownPath t ω (row i)) σ t ω-
    stoppedProcess (fun t ω ↦ E.ownPath t ω (row i)) σ (p ω) ω| < d i at hn
  rw [stoppedProcess_eq_of_le htσ,stoppedProcess_eq_of_le hpσ,
    ← E.own_driver_eq (hg ω hω).1,← E.own_driver_eq (hg ω hω).1] at hn
  exact hn

end
end MindFormal.StateExperiment
