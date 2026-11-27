import MindFormal.Run.OwnLinearNoise
import MindFormal.Run.SupportRecords
import MindFormal.Run.WorldProcess
import MindFormal.Tools.StoppedWindow
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Conditional future innovations of the existing own driver. Localization is
through the existing truncation levels, whose probability transfer is imported.
No independent future loading or globally bounded amplitude is required. -/

namespace MindFormal.StateExperiment
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- The conditional future excursion of any scalar functional of the own
driver, stopped at `σ`. The local loading cap is part of the event being priced,
so no pathwise enclosure or future innovation budget is supplied as a premise. -/
theorem ownLinearDuration_exp_bound
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) {τ σ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration τ)
    (hσ : IsStoppingTime E.ground.filtration σ) (h : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {d G : ℝ} (hd : 0 < d) (hV : 0 < G ^ 2 * h) :
    E.ground.μ.real {ω | ω ∈ A ∧
      (∃ t ≤ E.horizon,
        d ≤ |stoppedProcess (stoppedProcess (E.linearNoise a) σ)
          (fun ω ↦ τ ω + h) t ω -
            stoppedProcess (stoppedProcess (E.linearNoise a) σ) τ t ω|) ∧
      ∀ᵐ s : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 E.horizon)),
        τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω + h ∧ (s : WithTop ℝ≥0) ≤ σ ω →
          ∑ j, (∑ c, a c * E.ownLoading ω s c j) ^ 2 ≤ G ^ 2} ≤
      2 * Real.exp (-d ^ 2 / (2 * (G ^ 2 * h))) * E.ground.μ.real A := by
  have := E.ground.probability
  apply E.probability_le_of_levels
  intro k
  let f := E.levelLinearRow a k
  let g := fun j ↦ restrictPred (stopSet σ) (measurableSet_stopSet hσ) (f j)
  let B : Set Ω := {ω | ω ∈ A ∧ (∃ t ≤ E.horizon,
      d ≤ |stoppedProcess (itoVecCont E.ground.brownian E.horizon g)
        (fun ω ↦ τ ω + h) t ω -
          stoppedProcess (itoVecCont E.ground.brownian E.horizon g) τ t ω|) ∧
      sqIntegral E.horizon (fun z j ↦ eventWindowLoading hτ
        (isStoppingTime_add_const hτ h) hA g j z) ω ≤ ENNReal.ofReal (G ^ 2 * h)}
  have hb := eventDuration_exp_bound E.bridge.brownian E.completed g hτ h hA hd hV
  have hsub : {ω | ω ∈ A ∧
      (∃ t ≤ E.horizon,
        d ≤ |stoppedProcess (stoppedProcess (E.linearNoise a) σ)
          (fun ω ↦ τ ω + h) t ω -
            stoppedProcess (stoppedProcess (E.linearNoise a) σ) τ t ω|) ∧
      ∀ᵐ s : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 E.horizon)),
        τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω + h ∧ (s : WithTop ℝ≥0) ≤ σ ω →
          ∑ j, (∑ c, a c * E.ownLoading ω s c j) ^ 2 ≤ G ^ 2} ≤ᵐ[E.ground.μ]
        B ∪ {ω | (E.bridge.level k).ownExit ω < E.horizon} := by
    filter_upwards [E.levelLinear_ident a k,
      itoVecCont_stopSet E.bridge.brownian E.horizon f hσ,
      ae_sqIntegral_cut_eventDuration_le f hτ hσ h hA G] with ω hid hstop hQ hω
    by_cases hk : (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω
    · obtain ⟨hi, hl⟩ := hid hk
      have he : ∀ t, itoVecCont E.ground.brownian E.horizon g t ω =
          stoppedProcess (E.linearNoise a) σ t ω := by
        intro t
        exact (hstop t).trans (stoppedProcess_congr_path (fun s ↦ (hi s).symm) σ t)
      left
      refine ⟨hω.1, ?_, hQ ?_⟩
      · obtain ⟨t, ht, hat⟩ := hω.2.1
        refine ⟨t, ht, ?_⟩
        exact Eq.mpr (congrArg (fun u : ℝ ↦ d ≤ |u|)
          (congrArg₂ (fun x y : ℝ ↦ x-y)
            (stoppedProcess_congr_path he (fun ω ↦ τ ω+h) t)
            (stoppedProcess_congr_path he τ t))) hat
      · filter_upwards [hl, hω.2.2] with s hs hc htime
        
        calc
          _ = ∑ j, (∑ c, a c * E.ownLoading ω s c j) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ congrArg (fun u : ℝ ↦ u ^ 2) (hs j)
          _ ≤ _ := hc htime
    · exact Or.inr (not_le.mp hk)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans (add_le_add hb le_rfl))

/-- Scalar-coordinate specialization of the conditional own-driver estimate. -/
theorem ownDuration_exp_bound (c : CoordinateIndex (Fin N) n T Λ)
    {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ)
    (hσ : IsStoppingTime E.ground.filtration σ) (h : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {d G : ℝ} (hd : 0 < d) (hV : 0 < G ^ 2 * h) :
    E.ground.μ.real {ω | ω ∈ A ∧
      (∃ t ≤ E.horizon,
        d ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c) σ)
          (fun ω ↦ τ ω + h) t ω -
            stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c) σ) τ t ω|) ∧
      ∀ᵐ s : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 E.horizon)),
        τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω + h ∧ (s : WithTop ℝ≥0) ≤ σ ω →
          ∑ j, (E.ownLoading ω s c j) ^ 2 ≤ G ^ 2} ≤
      2 * Real.exp (-d ^ 2 / (2 * (G ^ 2 * h))) * E.ground.μ.real A := by
  let a : CoordinateIndex (Fin N) n T Λ → ℝ := Pi.single c 1
  have hlin : E.linearNoise a = fun t ω ↦ E.ownPath t ω c := by
    funext t ω
    change (∑ c', a c' * E.ownPath t ω c') = _
    rw [Finset.sum_eq_single c]
    · simp [a]
    · intro b _ hbc
      simp [a, hbc]
    · intro hc
      exact (hc (Finset.mem_univ c)).elim
  have hload : ∀ ω s j, (∑ c', a c' * E.ownLoading ω s c' j) =
      E.ownLoading ω s c j := by
    intro ω s j
    rw [Finset.sum_eq_single c]
    · simp [a]
    · intro b _ hbc
      simp [a, hbc]
    · intro hc
      exact (hc (Finset.mem_univ c)).elim
  simpa only [hlin, hload] using
    E.ownLinearDuration_exp_bound a hτ hσ h hA hd hV

/-- A native state-range exit, using any continuous finite read `Φ` of the
physical state. Boxes and shifted/scaled coordinate ranges are instances. -/
def ownRangeExit {K : Type*} [Fintype K]
    (Φ : MindState (Fin N) n T Λ → K → ℝ) (R : ℝ≥0) : Ω → WithTop ℝ≥0 :=
  exitTime (fun t ω ↦ Φ ((E.supportHistory ω).path t).val) R

/-- Adaptation of the already constructed own run derives the range-exit's
stopping property; this property is never assumed by the native corollary. -/
theorem isStoppingTime_ownRangeExit {K : Type*} [Fintype K]
    {Φ : MindState (Fin N) n T Λ → K → ℝ} (hΦ : Continuous Φ) (R : ℝ≥0) :
    IsStoppingTime E.ground.filtration (E.ownRangeExit Φ R) := by
  apply isStoppingTime_exitTime
  · intro t
    exact (hΦ.measurable.comp (measurable_subtype_coe.comp
      ((physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t))).stronglyMeasurable
  · intro ω
    exact hΦ.comp (continuous_subtype_val.comp (E.supportHistory ω).path.continuous)

/-- The positive-time state lies in the declared closed range up to its native
exit, including the exit endpoint by continuity. -/
theorem norm_le_of_le_ownRangeExit {K : Type*} [Fintype K]
    {Φ : MindState (Fin N) n T Λ → K → ℝ} (hΦ : Continuous Φ) {R : ℝ≥0}
    (ω : Ω) {s : ℝ≥0} (hs0 : 0 < s) (hs : (s : WithTop ℝ≥0) ≤ E.ownRangeExit Φ R ω) :
    ‖Φ ((E.supportHistory ω).path s).val‖ ≤ R :=
  norm_le_of_le_exitTime
    (Z := fun t ω ↦ Φ ((E.supportHistory ω).path t).val) (ω := ω) (hΦ.comp
    (continuous_subtype_val.comp (E.supportHistory ω).path.continuous)) hs0 hs

/-- Native range version of the row bound. `hcap` concerns primitive loading
coefficients at every physical state in the range and every chronological world
history. The actual input, pulse, range enclosure and stopping property are
derived from the existing own run. -/
theorem ownRangeDuration_exp_bound {K : Type*} [Fintype K]
    {Φ : MindState (Fin N) n T Λ → K → ℝ} (hΦ : Continuous Φ) (R : ℝ≥0)
    (c : CoordinateIndex (Fin N) n T Λ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration τ) (h : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {d G : ℝ} (hd : 0 < d) (hV : 0 < G ^ 2 * h)
    (hcap : ∀ ω ∈ A, ∀ hist, ChronologicalHistory hist →
      ∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
        τ ω < s → (s : WithTop ℝ≥0) ≤ τ ω+h → ∀ x : PhysicalState N n T Λ,
        ‖Φ x.val‖ ≤ R → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) →
          ∑ j, (E.mind.amplitude
            (x.val, strictPastInput E.world.world s hist ω, q) c j) ^ 2 ≤ G ^ 2) :
    E.ground.μ.real {ω | ω ∈ A ∧ ∃ t ≤ E.horizon,
      d ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c)
          (E.ownRangeExit Φ R)) (fun ω ↦ τ ω + h) t ω -
        stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c)
          (E.ownRangeExit Φ R)) τ t ω|} ≤
      2 * Real.exp (-d ^ 2 / (2 * (G ^ 2 * h))) * E.ground.μ.real A := by
  have := E.ground.probability
  have hσ := E.isStoppingTime_ownRangeExit hΦ R
  refine le_trans ?_ (E.ownDuration_exp_bound c hτ hσ h hA hd hV)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
    with ω hgood hω
  refine ⟨hω.1, hω.2, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs htime
  let X := E.supportHistory ω
  have hinput := constructed_input_formula E.own.data.toPhysicalNoiseData s ω
  rw [ite_eq_left hgood] at hinput
  have hstate : X.state (s : ℝ) = (X.path s).val := by
    change (X.path (s : ℝ).toNNReal).val = _
    rw [Real.toNNReal_coe]
  have hb := hcap ω hω.1 (((X.toFinite s).coupledHistory false).val)
    (((X.toFinite s).coupledHistory false).property) s hs htime.1 htime.2.1 (X.path s)
    (E.norm_le_of_le_ownRangeExit hΦ ω hs.1 htime.2.2) (X.pulse s) (X.pulse_mem s)
  change ∑ j, (E.mind.amplitude (X.state s, X.input s, X.pulse s) c j) ^ 2 ≤ G ^ 2
  rw [hstate, hinput]
  exact hb

/-- FR8's simultaneous row bill: each scalar conditional price is paid once.
No factorization of the rows' future laws is involved. -/
theorem ownRangeDuration_union_bound {K I : Type*} [Fintype K] [Fintype I]
    {Φ : MindState (Fin N) n T Λ → K → ℝ} (hΦ : Continuous Φ) (R : ℝ≥0)
    (c : I → CoordinateIndex (Fin N) n T Λ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration τ) (h : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (d G : I → ℝ) (hd : ∀ i, 0 < d i) (hV : ∀ i, 0 < G i ^ 2 * h)
    (hcap : ∀ i, ∀ ω ∈ A, ∀ hist, ChronologicalHistory hist →
      ∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
        τ ω < s → (s : WithTop ℝ≥0) ≤ τ ω+h → ∀ x : PhysicalState N n T Λ,
        ‖Φ x.val‖ ≤ R → ∀ q : Fin N → ℝ, (∀ j, q j ∈ ({0,1} : Set ℝ)) →
          ∑ j, (E.mind.amplitude
            (x.val, strictPastInput E.world.world s hist ω, q) (c i) j) ^ 2 ≤ G i ^ 2) :
    E.ground.μ.real (⋃ i, {ω | ω ∈ A ∧ ∃ t ≤ E.horizon,
      d i ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (c i))
          (E.ownRangeExit Φ R)) (fun ω ↦ τ ω + h) t ω -
        stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (c i))
          (E.ownRangeExit Φ R)) τ t ω|}) ≤
      (∑ i, 2 * Real.exp (-(d i) ^ 2 / (2 * (G i ^ 2 * h)))) * E.ground.μ.real A := by
  have := E.ground.probability
  refine (measureReal_iUnion_fintype_le _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦
    E.ownRangeDuration_exp_bound hΦ R (c i) hτ h hA (hd i) (hV i) (hcap i)

end
end MindFormal.StateExperiment
