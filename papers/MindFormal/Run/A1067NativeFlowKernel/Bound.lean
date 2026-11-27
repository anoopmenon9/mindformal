/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1067NativeFlowKernel.Ident
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **The finite Baire bounds** (P3-14 (2), P3-61 (C9)). On one Brownian ground knowing its null
sets at time `0`, let native runs of one admitted member receive, at each stimulus `z ∈ [0, 1]`,
the input path of a bounded input family Lipschitz in `z`, from a preparation `S₀(z)` known at time
`0` and continuous in `z` off one common null set, with empty pre-zero histories. For each radius
`R`, the flow data `Ψ_R(z, ·)` (the preparation and the continuous versions of the localized flows)
have measurable sections and are continuous in `z` for every sample off that null set, so the
expectation of the fixed functional of class `2𝔫_H + 1` (action by `H`) or `2𝔫_H + 2` (each first
action label) has the same class. At each `z` these expectations converge, as `R → ∞`, to the run's
probabilities, so the probability of any first action by `H` has class `2𝔫_H + 2` and that of each
first action label class `2𝔫_H + 3`, with `𝔫_H = 1 + ⌊H/ρ⌋` and `ρ` the focus pause. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory Set Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology

variable {N n p q m : ℕ} [NeZero N] {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}

/-- **The focus count** `𝔫_H = 1 + ⌊H/ρ⌋`. -/
def nH (H ρ : ℝ≥0) : ℕ := ⌊(H : ℝ) / ρ⌋₊ + 1

theorem measurable_flowData {k : ℕ} {H : ℝ≥0} (R : ℝ≥0)
    {Y : (Fin k → Fin N) → Par N n p q k → Ω → C(HorizonTime (H : ℝ), St N n p q)}
    (hYm : ∀ w θ, Measurable (Y w θ)) (hYc : ∀ w ω, Continuous fun θ ↦ Y w θ ω) (z : ℝ)
    {s : Ω → St N n p q} (hs : Measurable s) : Measurable (flowData R hYc z s) := by
  refine hs.prodMk (measurable_pi_iff.mpr fun w ↦ ?_)
  exact ContinuousMap.measurable_iff_eval.mpr fun x ↦ hYm w _

theorem continuous_flowData {k : ℕ} {H : ℝ≥0} (R : ℝ≥0)
    {Y : (Fin k → Fin N) → Par N n p q k → Ω → C(HorizonTime (H : ℝ), St N n p q)}
    (hYc : ∀ w ω, Continuous fun θ ↦ Y w θ ω) {S₀ : unitInterval → Ω → St N n p q} {ω : Ω}
    (hc : Continuous fun z ↦ S₀ z ω) :
    Continuous fun z : unitInterval ↦ flowData R hYc (z : ℝ) (S₀ z) ω := by
  refine hc.prodMk (continuous_pi fun w ↦ ?_)
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact (hYc w ω).comp (continuous_mkPar.comp (((clampBox_lipschitz R).continuous.comp
    (continuous_fst.comp continuous_snd)).prodMk ((continuous_subtype_val.comp
        continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))))

theorem measurableSet_actionSlot (E : NExp hB N n p q) (H : ℝ≥0) (P : ActionSlot (Fin N) → Prop)
    (hP : MeasurableSet {x | P x}) :
    MeasurableSet {ω | P ((E.observed.records H ω () false).val.val 0)} := by
  have hf : Measurable fun h : GroupClockHistories Unit (fun _ ↦ N) ↦ (h () false).val.val 0 :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply false).comp (measurable_pi_apply ()))))
  exact (hf.comp ((E.observed.measurable_records H).mono (ℱ.le H) le_rfl)) hP

open Classical in
/-- **The limit of the localized expectations**: at a stimulus where the functional reads the run's
record off the flow data at every large radius, the expectations converge to the probability. -/
theorem tendsto_integral_of_eventually {E : Type*} [MeasurableSpace E] {F : E → ℝ}
    (hF : Measurable F) (hF01 : ∀ e, F e ∈ Icc (0 : ℝ) 1) {Ψ : ℕ → Ω → E}
    (hΨ : ∀ R, Measurable (Ψ R)) {A : Set Ω} (hA : MeasurableSet A)
    (hev : ∀ᵐ ω ∂μ, ∀ᶠ R in atTop, F (Ψ R ω) = if ω ∈ A then 1 else 0) :
    Tendsto (fun R ↦ ∫ ω, F (Ψ R ω) ∂μ) atTop (𝓝 (μ A).toReal) := by
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ) (bound := fun _ ↦ (1 : ℝ))
    (F := fun R ω ↦ F (Ψ R ω)) (f := fun ω ↦ if ω ∈ A then (1 : ℝ) else 0)
    (fun R ↦ (hF.comp (hΨ R)).aestronglyMeasurable) (integrable_const 1)
    (fun R ↦ .of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF01 _).1]; exact (hF01 _).2)
    (by filter_upwards [hev] with ω h using tendsto_const_nhds.congr' (h.mono fun R h ↦ h.symm))
  have hi : ∫ ω, (if ω ∈ A then (1 : ℝ) else 0) ∂μ = (μ A).toReal := by
    rw [show (fun ω ↦ if ω ∈ A then (1 : ℝ) else 0) = A.indicator 1 from
      funext fun ω ↦ by by_cases h : ω ∈ A <;> simp [h], integral_indicator_one hA]
    rfl
  rwa [hi] at hlim

theorem opensMeasurableSpace_fData (k : ℕ) (H : ℝ≥0) :
    OpensMeasurableSpace (FData (St N n p q) k N H) := by
  have : SecondCountableTopologyEither (St N n p q)
      ((Fin k → Fin N) → C(St N n p q × (Fin k → ℝ), C(HorizonTime (H : ℝ), St N n p q))) :=
    secondCountableTopologyEither_of_left _ _
  exact Prod.opensMeasurableSpace

variable (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)
  (inp : InputFamily N) (H : ℝ≥0)

set_option maxHeartbeats 800000 in
-- The bound assembles the versions, the flow data, the functional and the two limits.
include hI in
/-- **The finite Baire bounds on one ground** (P3-14 (2), P3-61 (C9)). The probability of any
first action by `H` has class `2𝔫_H + 2`, and that of each first action label class `2𝔫_H + 3`, as
functions of the stimulus in `[0, 1]`. -/
theorem baire_bound (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) {ρ : ℝ≥0}
    (hρ : I.pause true = ρ) (S₀ : unitInterval → Ω → St N n p q)
    (hS₀ : ∀ z, StronglyMeasurable[ℱ 0] (S₀ z)) (hS₀c : ∀ᵐ ω ∂μ, Continuous fun z ↦ S₀ z ω)
    (E : unitInterval → NExp hB N n p q) (hmem : ∀ z, (E z).observed.member () = I)
    (hfloor : ∀ z, A674GeneralNoise.FloorOnly (E z))
    (hrel : ∀ z ω c, (E z).observed.release () ω c = 0)
    (hpulse : ∀ z ω i, (E z).observed.pulseRemaining () ω i = 0)
    (hin : ∀ z t ω, (E z).observed.input t ω () = inp.u z t)
    (hstart : ∀ z, ∀ᵐ ω ∂μ, (E z).observed.path () 0 ω = S₀ z ω) :
    BaireClass (2 * nH H ρ + 2) (fun z ↦
      (μ {ω | SlotFull (((E z).observed.records H ω () false).val.val 0)}).toReal) ∧
    ∀ l : Fin N, BaireClass (2 * nH H ρ + 3) (fun z ↦
      (μ {ω | (((E z).observed.records H ω () false).val.val 0).2 = Sum.inl l}).toReal) := by
  classical
  set k := nH H ρ
  have hk : ⌊(H : ℝ) / ρ⌋₊ < k := Nat.lt_succ_self _
  set U := inp.bound
  have := opensMeasurableSpace_fData (N := N) (n := n) (p := p) (q := q) k H
  have hver : ∀ (R : ℕ) (w : Fin k → Fin N), ∃ Y : Par N n p q k → Ω → C(HorizonTime (H : ℝ),
      St N n p q), (∀ θ, Measurable (Y θ)) ∧
      (∀ θ, Y θ =ᵐ[μ] pathOn H (flowSol I hI inp H ρ U R hB hnull w θ)
        (flowSol_spec I hI inp H ρ U R hB hnull w θ).1) ∧ ∀ ω, Continuous fun θ ↦ Y θ ω :=
    fun R w ↦ exists_flowVersion I hI inp H ρ U R hB hnull w
  choose Y hYm hY hYc using hver
  set Ψ : ℕ → unitInterval → Ω → FData (St N n p q) k N H := fun R z ω ↦
    flowData (R : ℝ≥0) (hYc R) (z : ℝ) (S₀ z) ω
  have hΨm : ∀ R z, Measurable (Ψ R z) := fun R z ↦
    measurable_flowData (R : ℝ≥0) (hYm R) (hYc R) (z : ℝ) ((hS₀ z).measurable.mono (ℱ.le 0) le_rfl)
  have hΨc : ∀ R, ∀ᵐ ω ∂μ, Continuous fun z ↦ Ψ R z ω := fun R ↦ by
    filter_upwards [hS₀c] with ω hω using continuous_flowData (R : ℝ≥0) (hYc R) hω
  set Gf := readG (q := q) I.reads true
  set Sf := readS (q := q) I.reads true
  set Ga := readG (q := q) I.reads false
  set Sa := readS (q := q) I.reads false
  have hGf := continuous_readG (q := q) I.reads true
  have hSf := continuous_readS (q := q) I.reads true
  have hGa := continuous_readG (q := q) I.reads false
  have hSa := continuous_readS (q := q) I.reads false
  -- the identification at each stimulus
  have hid : ∀ z : unitInterval, ∀ᵐ ω ∂μ, ∀ᶠ R : ℕ in atTop,
      actFn H Gf Sf ρ Ga (Ψ R z ω) =
        (if SlotFull (((E z).observed.records H ω () false).val.val 0) then 1 else 0) ∧
      ∀ l, markFn H Gf Sf ρ Ga Sa l (Ψ R z ω) =
        (if (((E z).observed.records H ω () false).val.val 0).2 = Sum.inl l then 1 else 0) := by
    intro z
    have hρz : ((E z).observed.member ()).pause true = ρ := by rw [hmem z, hρ]
    have h := flow_identifies I hI inp U hnull (E z) (hmem z) (hfloor z) (hrel z) (hpulse z) le_rfl
      (z : ℝ) (hin z) hρz hk Y hY hYc
    simp only [hmem z] at h
    filter_upwards [h, hstart z] with ω hω h0
    refine hω.mono fun R hR ↦ ?_
    have he : Ψ R z ω = flowData (R : ℝ≥0) (hYc R) (z : ℝ) (fun ω ↦ (E z).observed.path () 0 ω) ω
        := by
      simp only [Ψ, flowData, h0]
    rw [he]
    exact hR
  refine ⟨?_, fun l ↦ ?_⟩
  · have hF := baireClass_actFn H (ρ : ℝ) hGf hSf (k := k) hGa
    have hg : ∀ R : ℕ, BaireClass (2 * k + 1) fun z ↦ ∫ ω, actFn H Gf Sf ρ Ga (Ψ R z ω) ∂μ :=
      fun R ↦ baireClass_integral (hΨm R) (hΨc R) (2 * k + 1) hF (actFn_mem H ρ Gf Sf Ga)
    refine BaireClass.of_tendsto hg fun z ↦ ?_
    refine tendsto_integral_of_eventually hF.measurable (actFn_mem H ρ Gf Sf Ga) (hΨm · z)
      (measurableSet_actionSlot (E z) H (fun x ↦ SlotFull x)
        (measurable_snd (measurableSet_singleton (Sum.inr ()))).compl) ?_
    filter_upwards [hid z] with ω hω
    exact hω.mono fun R h ↦ by simpa only [mem_ofPred_eq] using h.1
  · have hF := baireClass_markFn H (ρ : ℝ) hGf hSf (k := k) hGa hSa l
    have hg : ∀ R : ℕ, BaireClass (2 * k + 2) fun z ↦ ∫ ω, markFn H Gf Sf ρ Ga Sa l (Ψ R z ω) ∂μ :=
      fun R ↦ baireClass_integral (hΨm R) (hΨc R) (2 * k + 2) hF (markFn_mem H ρ Gf Sf Ga Sa l)
    refine BaireClass.of_tendsto hg fun z ↦ ?_
    refine tendsto_integral_of_eventually hF.measurable (markFn_mem H ρ Gf Sf Ga Sa l) (hΨm · z)
      (measurableSet_actionSlot (E z) H (fun x ↦ x.2 = Sum.inl l)
        (measurable_snd (measurableSet_singleton (Sum.inl l)))) ?_
    filter_upwards [hid z] with ω hω
    exact hω.mono fun R h ↦ by
      rw [h.2 l]
      by_cases hc : (((E z).observed.records H ω () false).val.val 0).2 = Sum.inl l
      · simp [hc]
      · simp [hc]

end
end MindFormal.A1067NativeFlowKernel
