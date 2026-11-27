import MindFormal.Run.AccessibleOutcome.Corridor
set_option linter.style.header false

namespace MindFormal.AccessibleOutcome
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ≥0} {N n : ℕ} {T Λ : Type*}
  [Fintype T] [Fintype Λ]

/-- 02.20 RP17--18: primitive constant-invertible-loading experiment on
its original completed joint Brownian ground. The input is deterministic
only on the empty strict action past and only on this compact horizon;
all later world feedback and all learning coefficients are retained. -/
structure ConstantSetting (H : ℝ≥0) (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ : Type*) [Fintype T] [Fintype Λ] where
  mind : EquationInstance N n T Λ (Noisy N n T)
  admission : InstanceAdmission mind
  noise : ConstantInstanceNoise mind
  ground : EquationGround Ω (Noisy N n T)
  complete : CompletedEquationGround ground
  world : ConstructedWorld mind ground
  start : PhysicalState N n T Λ
  input : ℝ → Fin N → ℝ
  measurable_input : Measurable input
  inputBound : ℝ
  bound_nonneg : 0 ≤ inputBound
  bounded_input : ∀ t ∈ Icc 0 (H : ℝ), ‖input t‖ ≤ inputBound
  nonnegative_input : ∀ t ∈ Icc 0 (H : ℝ), 0 ≤ input t
  empty_input : ∀ᵐ ω ∂ground.μ, ∀ t ∈ Icc 0 (H : ℝ),
    strictPastInput world.world t (emptyHistory (Fin N)) ω = input t
  loading : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)
  loading_eq : ∀ v : Noisy N n T → ℝ, ∀ c,
    (∑ j, noise.matrix c j * v j) = fullLoading (Λ := Λ) loading v c

/-- 02.20 RP17: the deterministic full-drift data constructed from the
admitted coefficients and actual fixed initial information. -/
def ConstantSetting.deterministic (C : ConstantSetting H Ω N n T Λ) :=
  deterministicData C.mind C.admission C.start C.input C.measurable_input
    C.bound_nonneg C.bounded_input C.nonnegative_input

/-- 02.20 RP18: the actual native coupled global run, with its own
records, constructed from the admitted original equation ground. -/
def ConstantSetting.actual (C : ConstantSetting H Ω N n T Λ) (ω : Ω) :=
  admittedGlobal C.mind C.admission C.noise C.ground C.complete C.world C.start ω

/-- 02.20 RP18: the actual positive-time first native V-label event,
including an action at the terminal horizon. -/
def ConstantSetting.firstLabel (C : ConstantSetting H Ω N n T Λ) (i : Fin N) : Set Ω :=
  {ω | ∃ t ∈ Ioc 0 (H : ℝ), (((C.actual ω).native H false).search 0).event = some (t, i)}

/-- 02.20 RP18: the full original-source translated rectangular event,
with the control constructed from the proposed path and complete drift. -/
def ConstantSetting.sourceTube (C : ConstantSetting H Ω N n T Λ) {i : Fin N}
    (P : Corridor C.deterministic i) (he : P.FiniteEnergy C.loading) (r : ℝ) : Set Ω :=
  {ω | ∀ j, ∀ t ≤ H, |C.ground.brownian j t ω -
    DeterministicBrownianShift.Joint.primitive H (P.control C.loading he) j t| < r}

/-- 02.20 RP18: common original-ground identification of every actual
loaded source and every deterministic empty-history input. -/
theorem ConstantSetting.ae_fields (C : ConstantSetting H Ω N n T Λ) :
    ∀ᵐ ω ∂C.ground.μ,
      (∀ t, (C.actual ω).driver t =
        fullLoading C.loading (fun j ↦ C.ground.brownian j t ω)) ∧
      (∀ t ∈ Icc 0 (H : ℝ),
        ((C.actual ω).toFinite H).world.input (emptyHistory (Fin N)) t = C.input t) := by
  filter_upwards [ae_admitted_fields C.mind C.admission C.noise C.ground C.complete
    C.world C.start C.loading C.loading_eq, C.empty_input] with ω hω hu
  refine ⟨hω.1, ?_⟩
  intro t ht
  change (C.actual ω).read (max t 0) (actionPast (max t 0) (emptyHistory (Fin N))) = _
  dsimp only [ConstantSetting.actual]
  rw [hω.2]
  simpa only [strictPastInput, max_eq_left ht.1] using hu t ht

/-- 02.20 RP18: a native first action cannot occur at zero when all
initial action guards are strictly negative. No positive-hit premise is used. -/
theorem first_event_positive (D : PhysicalCouplingData H N n T Λ)
    (h₀ : ∀ j, D.guard false D.start j < 0) {t : ℝ} {i : Fin N}
    (ht : 0 ≤ t)
    (he : ((D.flow.schedule D.coupledHistory false).search 0).event = some (t, i)) :
    0 < t := by
  by_contra hn
  have hz : t = 0 := le_antisymm (le_of_not_gt hn) ht
  subst t
  have hq := ((D.flow.schedule D.coupledHistory false).search 0).attained 0 i he |>.2.2
  have hs : (D.flow.path D.coupledHistory).IccExtend H.coe_nonneg 0 = D.start := by
    change (D.physicalPath D.coupledHistory).IccExtend H.coe_nonneg 0 = D.start
    rw [show (D.physicalPath D.coupledHistory).IccExtend H.coe_nonneg 0 =
      D.physicalPath D.coupledHistory ⟨0, le_rfl, H.coe_nonneg⟩ from
        Set.IccExtend_val H.coe_nonneg (D.physicalPath D.coupledHistory)
          ⟨0, le_rfl, H.coe_nonneg⟩]
    apply Subtype.ext
    exact (physical_response_spec D D.coupledHistory).1
  change 0 ≤ D.guard false ((D.flow.path D.coupledHistory).IccExtend H.coe_nonneg 0) i at hq
  rw [hs] at hq
  exact (not_le_of_gt (h₀ i)) hq

set_option maxHeartbeats 1000000 in
-- This wrapper identifies the admitted full native flow before applying the compact estimate.
/-- 02.20 RP18: the original translated tube implies the ACTUAL positive
time first native V-label by H. The full reflected comparison, no preceding
focus, strict rival exclusion and first-event attainment are all derived;
no actual path, event, pulse or solution identity is a hypothesis. -/
theorem ConstantSetting.tube_prefix (C : ConstantSetting H Ω N n T Λ) {i : Fin N}
    (P : Corridor C.deterministic i) (he : P.FiniteEnergy C.loading)
    {r : ℝ} (hr : 0 < r) (hc : P.error C.loading C.inputBound r < P.clearance) :
    ∀ᵐ ω ∂C.ground.μ, ω ∈ C.sourceTube P he r →
      ∃ t ∈ Ioc 0 (H : ℝ), (((C.actual ω).native H false).search 0).event = some (t, i) ∧
        ∀ s ∈ Icc 0 t, ‖(C.actual ω).state s - P.state s‖ < P.clearance := by
  filter_upwards [C.ae_fields] with ω hω hTube
  let D := (C.actual ω).toFinite H
  have hinput : ∀ s ∈ Icc 0 (H : ℝ),
      D.world.input (emptyHistory (Fin N)) s =
        C.deterministic.world.input (emptyHistory (Fin N)) s := by
    intro s hs
    rw [hω.2 s hs]
    change C.input s = C.input (max s 0)
    rw [max_eq_left hs.1]
  have href := referenceInnovation_congr D C.deterministic P.path P.physical rfl rfl hinput
  have hdriver (t : HorizonTime H) :
      ‖D.driver t - referenceInnovation D P.path P.physical t‖ ≤
        ‖C.loading.toContinuousLinearMap‖ * r := by
    rw [href, ← P.control_reference C.loading he t]
    have ht₀ : 0 ≤ (t : ℝ) := t.property.1
    change ‖(C.actual ω).driver ⟨t, ht₀⟩ - fullLoading C.loading
      (fun j ↦ DeterministicBrownianShift.Joint.primitive H (P.control C.loading he)
        j ⟨t, ht₀⟩)‖ ≤ _
    rw [hω.1 ⟨t, ht₀⟩]
    rw [← map_sub]
    apply (loading_norm_le C.loading _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro j
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (hTube j ⟨t, ht₀⟩ (by exact_mod_cast t.property.2)).le
  obtain ⟨t, ht, hevent, hfocus⟩ := native_label_corridor D P.path P.physical P.initial i
    C.bound_nonneg (norm_nonneg _) P.clearance_pos (mul_nonneg (norm_nonneg _) hr.le)
    (by intro s hs; rw [hω.2 s hs]; exact C.bounded_input s hs)
    (fun t ↦ ContinuousMap.norm_coe_le_norm P.path t) hdriver hc
    P.focus_clearance P.rival_clearance P.terminal_qualification
  have hquiet := quiet_corridor D P.path P.physical P.initial C.bound_nonneg
    (norm_nonneg _) P.clearance_pos (mul_nonneg (norm_nonneg _) hr.le)
    (by intro s hs; rw [hω.2 s hs]; exact C.bounded_input s hs)
    (fun t ↦ ContinuousMap.norm_coe_le_norm P.path t) hdriver hc
  have hpath := first_prefix_empty D.flow D.coupledHistory
    (physical_coupled_history_spec D) hevent hfocus
  refine ⟨t, ⟨first_event_positive D P.initial_unqualified ht.1 hevent, ht.2⟩, ?_, ?_⟩
  · rw [physicalGlobal_native_event]
    exact hevent
  · intro s hs
    let a : HorizonTime H := ⟨s, hs.1, hs.2.trans ht.2⟩
    have hstate : (C.actual ω).state s = D.response (emptyClocks N) a := by
      rw [physicalGlobal_state_eq (C.actual ω) H s a.property]
      change (D.response D.coupledHistory).IccExtend H.coe_nonneg s = _
      erw [show (D.response D.coupledHistory).IccExtend H.coe_nonneg s =
        D.response D.coupledHistory a from
          Set.IccExtend_val H.coe_nonneg (D.response D.coupledHistory) a]
      exact congrArg Subtype.val (hpath a hs.2)
    rw [hstate]
    exact (hquiet a).2

/-- 02.20 RP18: the derived actual-prefix corridor implies the positive
time first native label, including terminal qualification and fixed priority. -/
theorem ConstantSetting.tube_firstLabel (C : ConstantSetting H Ω N n T Λ) {i : Fin N}
    (P : Corridor C.deterministic i) (he : P.FiniteEnergy C.loading)
    {r : ℝ} (hr : 0 < r) (hc : P.error C.loading C.inputBound r < P.clearance) :
    C.sourceTube P he r ≤ᵐ[C.ground.μ] C.firstLabel i := by
  filter_upwards [C.tube_prefix P he hr hc] with ω hω hTube
  obtain ⟨t, ht, hevent, _⟩ := hω hTube
  exact ⟨t, ht, hevent⟩

/-- 02.20 RP18: the exact absorbing-series Cameron--Martin price for the
actual first native label, with the source's complete inverse-loading energy. -/
theorem ConstantSetting.firstLabel_price (C : ConstantSetting H Ω N n T Λ)
    (hH : 0 < H) {i : Fin N} (P : Corridor C.deterministic i)
    (he : P.FiniteEnergy C.loading) {r : ℝ} (hr : 0 < r)
    (hc : P.error C.loading C.inputBound r < P.clearance) :
    BrownianAbsorption.survivalSeries (BrownianAbsorption.ell (H : ℝ) r) ^
        (2 * Fintype.card (Noisy N n T)) * Real.exp (-P.energy C.loading) ≤
      C.ground.μ.real (C.firstLabel i) := by
  let := C.ground.probability
  have h := DeterministicBrownianShift.Joint.translated_tube_price
    (groundFiltration C.ground) hH (P.control C.loading he) hr
  rw [P.control_energy] at h
  exact h.trans (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (C.tube_firstLabel P he hr hc)))

/-- 02.20 RP18: the printed positive two-term lower factor to twice the
number of ALL noisy I--III scalar coordinates, times exp(-Q), bounds the
actual first-label probability on the original ground. -/
theorem ConstantSetting.firstLabel_lower_bound (C : ConstantSetting H Ω N n T Λ)
    (hH : 0 < H) {i : Fin N} (P : Corridor C.deterministic i)
    (he : P.FiniteEnergy C.loading) {r : ℝ} (hr : 0 < r)
    (hc : P.error C.loading C.inputBound r < P.clearance) :
    0 < BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) r) ^
        (2 * Fintype.card (Noisy N n T)) * Real.exp (-P.energy C.loading) ∧
      BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) r) ^
          (2 * Fintype.card (Noisy N n T)) * Real.exp (-P.energy C.loading) ≤
        C.ground.μ.real (C.firstLabel i) := by
  let := C.ground.probability
  have h := DeterministicBrownianShift.Joint.translated_tube_lower_bound
    (groundFiltration C.ground) hH (P.control C.loading he) hr
  rw [P.control_energy] at h
  exact ⟨h.1, h.2.trans (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (C.tube_firstLabel P he hr hc)))⟩

end
end MindFormal.AccessibleOutcome
