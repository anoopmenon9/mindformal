import MindFormal.Run.AccessibleOutcome.Price
set_option linter.style.header false

namespace MindFormal.AccessibleOutcome
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ≥0} {N n : ℕ} {T Λ : Type*}
  [Fintype T] [Fintype Λ]

/-- 02.20 RP18: the original-source strict translated tube is null
measurable, by the jointly measurable continuous version on one common event. -/
theorem ConstantSetting.sourceTube_nullMeasurable (C : ConstantSetting H Ω N n T Λ)
    {i : Fin N} (P : Corridor C.deterministic i) (he : P.FiniteEnergy C.loading)
    {r : ℝ} (hr : 0 < r) : NullMeasurableSet (C.sourceTube P he r) C.ground.μ := by
  let hB := groundFiltration C.ground
  let f := P.control C.loading he
  have hm : MeasurableSet {ω | ∀ j,
      ‖DeterministicBrownianShift.Joint.correctedPaths hB H f ω j‖ < r} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt
      ((measurable_pi_apply j).comp
        (DeterministicBrownianShift.Joint.correctedPaths_measurable hB H f)).norm
      measurable_const
  exact hm.nullMeasurableSet.congr
    (DeterministicBrownianShift.Joint.corrected_ball_version hB H f hr)

/-- 02.20 RP18: different first native labels are disjoint actual events,
including all finite endpoint and priority conventions. -/
theorem ConstantSetting.firstLabel_disjoint (C : ConstantSetting H Ω N n T Λ)
    {i j : Fin N} (hij : i ≠ j) : Disjoint (C.firstLabel i) (C.firstLabel j) := by
  apply Set.disjoint_left.mpr
  rintro ω ⟨s, _, hs⟩ ⟨t, _, ht⟩
  have hp := Option.some.inj (hs.symm.trans ht)
  exact hij (congrArg Prod.snd hp)

/-- 02.20 RP18: every alternative first label is bounded above by one
minus the printed lower price for an accessible label. Only the constructed
source tube's null measurability is needed for the complement identity. -/
theorem ConstantSetting.firstLabel_upper_bound (C : ConstantSetting H Ω N n T Λ)
    (hH : 0 < H) {i j : Fin N} (hij : i ≠ j) (P : Corridor C.deterministic i)
    (he : P.FiniteEnergy C.loading) {r : ℝ} (hr : 0 < r)
    (hc : P.error C.loading C.inputBound r < P.clearance) :
    C.ground.μ.real (C.firstLabel j) ≤ 1 -
      BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) r) ^
        (2 * Fintype.card (Noisy N n T)) * Real.exp (-P.energy C.loading) := by
  let := C.ground.probability
  have hsub : C.firstLabel j ≤ᵐ[C.ground.μ] (C.sourceTube P he r)ᶜ := by
    filter_upwards [C.tube_firstLabel P he hr hc] with ω hω hj hi
    exact Set.disjoint_left.mp (C.firstLabel_disjoint hij) (hω hi) hj
  have hm := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  change C.ground.μ.real (C.firstLabel j) ≤ C.ground.μ.real (C.sourceTube P he r)ᶜ at hm
  rw [measureReal_compl₀ (C.sourceTube_nullMeasurable P he hr), probReal_univ] at hm
  have h := DeterministicBrownianShift.Joint.translated_tube_lower_bound
    (groundFiltration C.ground) hH (P.control C.loading he) hr
  rw [P.control_energy] at h
  exact hm.trans (sub_le_sub_left h.2 1)

/-- 02.20 RP18: if two distinct labels have their own accessible proposed
corridors and finite-energy holds, each has the printed positive native
chance; their actual events are disjoint and both complementary upper bounds
hold. This supplies no uniform bound when the source margins become thin. -/
theorem ConstantSetting.two_outcomes (C : ConstantSetting H Ω N n T Λ)
    (hH : 0 < H) {i j : Fin N} (hij : i ≠ j)
    (P : Corridor C.deterministic i) (R : Corridor C.deterministic j)
    (heP : P.FiniteEnergy C.loading) (heR : R.FiniteEnergy C.loading)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hcP : P.error C.loading C.inputBound r < P.clearance)
    (hcR : R.error C.loading C.inputBound s < R.clearance) :
    Disjoint (C.firstLabel i) (C.firstLabel j) ∧
      0 < C.ground.μ.real (C.firstLabel i) ∧
      0 < C.ground.μ.real (C.firstLabel j) ∧
      C.ground.μ.real (C.firstLabel j) ≤ 1 -
        BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) r) ^
          (2 * Fintype.card (Noisy N n T)) * Real.exp (-P.energy C.loading) ∧
      C.ground.μ.real (C.firstLabel i) ≤ 1 -
        BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) s) ^
          (2 * Fintype.card (Noisy N n T)) * Real.exp (-R.energy C.loading) := by
  have hp := C.firstLabel_lower_bound hH P heP hr hcP
  have hq := C.firstLabel_lower_bound hH R heR hs hcR
  exact ⟨C.firstLabel_disjoint hij, hp.1.trans_le hp.2, hq.1.trans_le hq.2,
    C.firstLabel_upper_bound hH hij P heP hr hcP,
    C.firstLabel_upper_bound hH hij.symm R heR hs hcR⟩

/-- 02.20 support characterization: the constructed actual global path
is measurable on the original completed ground. Native clocks and the causal
world remain those of the admitted equation, including after the first act. -/
theorem ConstantSetting.path_measurable (C : ConstantSetting H Ω N n T Λ) :
    Measurable (fun ω ↦ (C.actual ω).path) :=
  (physicalBrownian_adapted_stopping
    (admittedConstantData C.mind C.admission C.noise C.ground C.complete C.world
      ⟨fun _ ↦ C.start, measurable_const⟩).toPhysicalNoiseData).2.2.2.1

/-- 02.20 support characterization: a robust strict open path alternative
has positive ORIGINAL-ground probability exactly when it meets the actual
path distribution's support. No invertibility necessity or assertion about a
tie-boundary alternative is made. -/
theorem ConstantSetting.open_alternative (C : ConstantSetting H Ω N n T Λ)
    {A : Set C(ℝ≥0, PhysicalState N n T Λ)} (hA : IsOpen A) :
    0 < C.ground.μ {ω | (C.actual ω).path ∈ A} ↔
      (A ∩ (C.ground.μ.map (fun ω ↦ (C.actual ω).path)).support).Nonempty := by
  have h := BrownianAbsorption.open_pos_iff_meets_support
    (C.ground.μ.map (fun ω ↦ (C.actual ω).path)) hA
  rw [Measure.map_apply C.path_measurable hA.measurableSet] at h
  exact h

/-- 02.20 RP18: strict geometric clearance always allows a positive
source radius satisfying the reflected error inequality. The radius depends
on the corridor and full coefficient constant, so no uniform price is asserted. -/
theorem ConstantSetting.small_radius (C : ConstantSetting H Ω N n T Λ)
    {i : Fin N} (P : Corridor C.deterministic i) :
    ∃ r : ℝ, 0 < r ∧ P.error C.loading C.inputBound r < P.clearance :=
  P.small_radius C.loading C.inputBound

/-- 02.20 RP18: existence of an accessible finite-energy corridor gives
positive actual first-label probability; choosing a preserving Brownian radius
is a conclusion, not a premise of this qualitative consequence. -/
theorem ConstantSetting.firstLabel_pos (C : ConstantSetting H Ω N n T Λ)
    (hH : 0 < H) {i : Fin N} (P : Corridor C.deterministic i)
    (he : P.FiniteEnergy C.loading) : 0 < C.ground.μ.real (C.firstLabel i) := by
  obtain ⟨r, hr, hc⟩ := C.small_radius P
  exact (C.firstLabel_lower_bound hH P he hr hc).1.trans_le
    (C.firstLabel_lower_bound hH P he hr hc).2

end
end MindFormal.AccessibleOutcome
