/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1067NativeFlowKernel.Bound
import MindFormal.Run.A914PrimitiveLaw.LawUnique
import MindFormal.Run.A914PrimitiveLaw.Product
import MindFormal.Run.A914PrimitiveLaw.Lift
import MindFormal.Run.A1017BlankCoding.Choice
import MindFormal.Run.A961NativeCoding.Experiment
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option maxSynthPendingDepth 8

/-! **One first-action record law at each command** (P3-21 Lemma 1, the law kernel). The law of
the original source paths is the same on every Brownian ground: the sources are independent, each
with the Gaussian limit law of its values, and a Borel set of continuous paths is a set of their
values. A native run at a constant command, read on the usual augmentation of its ground, is
presented by the constant choice presentation; its primitives (start of law `prep`, empty
releases and
pulses, source paths) have one law. By the uniqueness in law of complete experiments, every native
realization at the command has the same law of its first action slot at `H`. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld A914PrimitiveLaw A1017BlankCoding
open scoped NNReal ENNReal

/-! ### The law of the source paths -/

section Source
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

theorem map_sourceValues (hB : BrownianFiltration μ ℱ B) :
    μ.map (fun ω (p : J × ℝ≥0) ↦ B p.1 p.2 ω) =
      (Measure.pi fun _ : J ↦ gaussianLimit).map (fun f p ↦ f p.1 p.2) := by
  have hm : ∀ j, Measurable fun ω ↦ fun t ↦ B j t ω := fun j ↦
    measurable_pi_iff.mpr fun t ↦ ((hB.adapted j t).measurable.mono (ℱ.le t) le_rfl)
  have hpi : μ.map (fun ω j ↦ fun t ↦ B j t ω) = Measure.pi fun _ : J ↦ gaussianLimit := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hm j).aemeasurable).mp hB.joint_independent]
    congr 1
    funext j
    exact ((hB.brownian j).toIsPreBrownianReal.hasLaw_gaussianLimit (hm j).aemeasurable).map_eq
  have hu : Measurable fun (f : J → ℝ≥0 → ℝ) (p : J × ℝ≥0) ↦ f p.1 p.2 :=
    measurable_pi_iff.mpr fun p : J × ℝ≥0 ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  rw [← hpi, Measure.map_map hu (measurable_pi_iff.mpr hm)]
  rfl

end Source

section Prim
variable {A J : Type*} [Fintype A] [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] {Z : Type*} [MeasurableSpace Z]
  {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
  {ℱ₁ : Filtration ℝ≥0 ‹MeasurableSpace Ω₁›} {ℱ₂ : Filtration ℝ≥0 ‹MeasurableSpace Ω₂›}
  [ℱ₁.IsRightContinuous] [ℱ₂.IsRightContinuous]
  {B₁ : J → ℝ≥0 → Ω₁ → ℝ} {B₂ : J → ℝ≥0 → Ω₂ → ℝ}
  {hB₁ : BrownianFiltration μ₁ ℱ₁ B₁} {hB₂ : BrownianFiltration μ₂ ℱ₂ B₂}

theorem map_primitives_source_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} [ℱ.IsRightContinuous]
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) {ζ : Ω → Z}
    (hm : Measurable fun ω ↦ (primitives E ζ ω).2) {T' : Set (J × ℝ≥0 → ℝ)}
    (hT' : MeasurableSet T') :
    μ.map (fun ω ↦ (primitives E ζ ω).2) (sourceValues ⁻¹' T') =
      (Measure.pi fun _ : J ↦ gaussianLimit).map (fun f p ↦ f p.1 p.2) T' := by
  have hv : Measurable fun ω (p : J × ℝ≥0) ↦ B p.1 p.2 ω := measurable_pi_iff.mpr
    fun p : J × ℝ≥0 ↦ ((hB.adapted p.1 p.2).measurable.mono (ℱ.le p.2) le_rfl)
  rw [Measure.map_apply hm (measurable_sourceValues hT'), ← map_sourceValues hB,
    Measure.map_apply hv hT']
  refine measure_congr ?_
  filter_upwards [primitives_mod (E := E) (ζ := ζ)] with ω h
  change (sourceValues (primitives E ζ ω).2 ∈ T') = ((fun p : J × ℝ≥0 ↦ B p.1 p.2 ω) ∈ T')
  congr 1
  funext p
  exact h p.1 p.2

/-- **The source paths have one law on every ground.** -/
theorem map_primitives_source_eq (hnull₁ : ∀ s : Set Ω₁, μ₁ s = 0 → MeasurableSet[ℱ₁ 0] s)
    (hnull₂ : ∀ s : Set Ω₂, μ₂ s = 0 → MeasurableSet[ℱ₂ 0] s)
    (E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₁)
    (E₂ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₂)
    {ζ₁ : Ω₁ → Z} {ζ₂ : Ω₂ → Z} (hζ₁ : Measurable[ℱ₁ 0] ζ₁) (hζ₂ : Measurable[ℱ₂ 0] ζ₂) :
    μ₁.map (fun ω ↦ (primitives E₁ ζ₁ ω).2) = μ₂.map (fun ω ↦ (primitives E₂ ζ₂ ω).2) := by
  have hm₁ : Measurable fun ω ↦ (primitives E₁ ζ₁ ω).2 :=
    measurable_snd.comp (primitives_measurable hnull₁ hζ₁)
  have hm₂ : Measurable fun ω ↦ (primitives E₂ ζ₂ ω).2 :=
    measurable_snd.comp (primitives_measurable hnull₂ hζ₂)
  ext T hT
  obtain ⟨T', hT', rfl⟩ := exists_values_preimage hT
  rw [map_primitives_source_apply E₁ hm₁ hT', map_primitives_source_apply E₂ hm₂ hT']

end Prim

/-! ### The constant choice presentation -/

variable {N n p q m : ℕ}

/-- **The constant choice presentation** at a nonnegative command. -/
def choicePres (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (inp : Fin N) {z : ℝ}
    (hz : 0 ≤ z) : Presentation Unit (fun _ ↦ N) (fun _ ↦ I.sensed) Unit where
  emit _ _ _ _ := choiceInput inp I.sensed z
  joint := measurable_const
  bound _ _ _ := ⟨z, hz, fun _ _ ↦ (pi_norm_le_iff_of_nonneg hz).mpr fun _ ↦
    (pi_norm_le_iff_of_nonneg hz).mpr fun i ↦ by
      rw [Real.norm_eq_abs]; exact abs_choiceInput_le inp I.sensed hz i⟩
  nonnegative _ _ _ := fun _ i ↦ choiceInput_nonneg inp I.sensed hz i
  off_sensed _ _ _ _ _ hi := choiceInput_off inp _ hi

/-! ### The first action slot at `H` from the run code -/

open Classical in
/-- The first action slot at `H`, read from the window code at `⌈H⌉`. -/
def slotAtH (H : ℝ≥0)
    (x : NativePathSpace Unit (fun _ ↦ N) (fun _ ↦ n) (fun _ ↦ Fin p) (fun _ ↦ Fin q) ×
      NativeWindowCode Unit (fun _ ↦ N)) : ActionSlot (Fin N) :=
  if slotTime (x.2 ⌈H⌉₊ () false 0) ≤ (H : WithTop ℝ≥0) then x.2 ⌈H⌉₊ () false 0
    else emptyActionSlot (Fin N)

theorem measurable_slotAtH (H : ℝ≥0) :
    Measurable (slotAtH (N := N) (n := n) (p := p) (q := q) H) := by
  classical
  have hs : Measurable fun x : NativePathSpace Unit (fun _ ↦ N) (fun _ ↦ n) (fun _ ↦ Fin p)
      (fun _ ↦ Fin q) × NativeWindowCode Unit (fun _ ↦ N) ↦ x.2 ⌈H⌉₊ () false 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply false).comp ((measurable_pi_apply ()).comp
      ((measurable_pi_apply ⌈H⌉₊).comp measurable_snd)))
  have ht : Measurable fun a : ActionSlot (Fin N) ↦ slotTime a :=
    (measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp measurable_fst))
  exact Measurable.ite (measurableSet_le (ht.comp hs) measurable_const) hs measurable_const

theorem slotAtH_runCode {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (r : ObservedContinuation μ ℱ Unit (fun _ ↦ N) (fun _ ↦ n) (fun _ ↦ Fin p) (fun _ ↦ Fin q)
      (Fin m)) (H : ℝ≥0) (ω : Ω) :
    slotAtH H (runCode r ω) = (r.records H ω () false).val.val 0 := by
  have h := congrArg (fun h : ClockHistories N ↦ (h false).val.val 0)
    (r.records_prefix (Nat.le_ceil H) ω ())
  rw [h]
  change _ = (censorHistory (H : WithTop ℝ≥0) (r.records ⌈H⌉₊ ω () false).val).val 0
  rw [censorHistory_val]
  rfl

/-! ### Uniqueness of the record law -/

theorem map_completion_eq' {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → X} (hf : Measurable f) :
    (μ.completion).map (fun ω : NullMeasurableSpace Ω μ ↦ f (ofCompl μ ω)) = μ.map f := by
  change (μ.completion).map (f ∘ ofCompl μ) = _
  rw [← Measure.map_map hf measurable_ofCompl, (measurePreserving_ofCompl (μ := μ)).map_eq]

/-- The entering data of a start with empty pre-zero histories. -/
def enterOf (s : St N n p q) :
    A759CompleteRestart.MindsEntering Unit (fun _ ↦ N) (fun _ ↦ n) (fun _ ↦ Fin p) (fun _ ↦ Fin
        q) × Unit :=
  (((fun _ ↦ s), ((fun _ _ ↦ 0), (fun _ _ ↦ 0))), ())

theorem measurable_enterOf : Measurable (enterOf (N := N) (n := n) (p := p) (q := q)) := by
  unfold enterOf
  fun_prop

/-- The entering law of a native run with empty pre-zero histories. -/
theorem map_primitives_enter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Fin m → ℝ≥0 → Ω → ℝ}
    {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := Unit) (N := fun _ ↦ N) (n := fun _ ↦ n) (V := fun _ ↦ Fin p)
      (Λ := fun _ ↦ Fin q) hB)
    (hrel : ∀ ω c, E.observed.release () ω c = 0)
    (hpulse : ∀ ω i, E.observed.pulseRemaining () ω i = 0)
    {prep : Measure (St N n p q)} (hstart : μ.map (fun ω ↦ E.observed.path () 0 ω) = prep) :
    μ.map (fun ω ↦ (primitives E (fun _ ↦ ()) ω).1) = prep.map enterOf := by
  have hs : Measurable fun ω ↦ E.observed.path () 0 ω :=
    (E.observed.adapted () 0).measurable.mono (ℱ.le 0) le_rfl
  have he : (fun ω ↦ (primitives E (fun _ ↦ ()) ω).1) =
      enterOf ∘ fun ω ↦ E.observed.path () 0 ω := by
    funext ω
    simp only [primitives, A759CompleteRestart.entering, Function.comp, enterOf]
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
    · funext a c; exact hrel ω c
    · funext a i; exact hpulse ω i
  rw [he, ← Measure.map_map measurable_enterOf hs, hstart]

/-- **On grounds with the usual conditions, two presented native runs with one entering law have
one law of the first action slot at `H`.** -/
theorem slot_law_eq_of_presented (I : EquationInstance N n (Fin p) (Fin q) (Fin m))
    (adm : HSInstanceAdmission I)
    (P : Presentation Unit (fun _ ↦ N) (fun _ ↦ I.sensed) Unit)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁}
    {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {ℱ₁ : Filtration ℝ≥0 ‹MeasurableSpace Ω₁›} {ℱ₂ : Filtration ℝ≥0 ‹MeasurableSpace Ω₂›}
    [ℱ₁.IsRightContinuous] [ℱ₂.IsRightContinuous]
    {B₁ : Fin m → ℝ≥0 → Ω₁ → ℝ} {B₂ : Fin m → ℝ≥0 → Ω₂ → ℝ}
    {hB₁ : BrownianFiltration μ₁ ℱ₁ B₁} {hB₂ : BrownianFiltration μ₂ ℱ₂ B₂}
    (hnull₁ : ∀ s : Set Ω₁, μ₁ s = 0 → MeasurableSet[ℱ₁ 0] s)
    (hnull₂ : ∀ s : Set Ω₂, μ₂ s = 0 → MeasurableSet[ℱ₂ 0] s)
    (E₁ : CompleteExperiment (A := Unit) (N := fun _ ↦ N) (n := fun _ ↦ n) (V := fun _ ↦ Fin p)
      (Λ := fun _ ↦ Fin q) hB₁)
    (E₂ : CompleteExperiment (A := Unit) (N := fun _ ↦ N) (n := fun _ ↦ n) (V := fun _ ↦ Fin p)
      (Λ := fun _ ↦ Fin q) hB₂)
    (hP₁ : Presented (fun _ ↦ I) E₁ P (fun _ ↦ ())) (hP₂ : Presented (fun _ ↦ I) E₂ P (fun _ ↦ ()))
    (hent : μ₁.map (fun ω ↦ (primitives E₁ (fun _ ↦ ()) ω).1) =
      μ₂.map (fun ω ↦ (primitives E₂ (fun _ ↦ ()) ω).1)) (H : ℝ≥0) :
    μ₁.map (fun ω ↦ (E₁.observed.records H ω () false).val.val 0) =
      μ₂.map (fun ω ↦ (E₂.observed.records H ω () false).val.val 0) := by
  have hlaw : primLaw μ₁ E₁ (fun _ ↦ ()) = primLaw μ₂ E₂ (fun _ ↦ ()) := by
    rw [primLaw_eq_prod hnull₁ hP₁.zeta, primLaw_eq_prod hnull₂ hP₂.zeta, hent,
      map_primitives_source_eq hnull₁ hnull₂ E₁ E₂ hP₁.zeta hP₂.zeta]
  have hu := law_unique (fun _ ↦ I) (fun _ ↦ adm) P hnull₁ hnull₂ hP₁ hP₂ hlaw
  have h1 : (fun ω ↦ (E₁.observed.records H ω () false).val.val 0) =
      slotAtH H ∘ runCode E₁.observed := funext fun ω ↦ (slotAtH_runCode _ H ω).symm
  have h2 : (fun ω ↦ (E₂.observed.records H ω () false).val.val 0) =
      slotAtH H ∘ runCode E₂.observed := funext fun ω ↦ (slotAtH_runCode _ H ω).symm
  rw [h1, h2, ← Measure.map_map (measurable_slotAtH H) (measurable_runCode _),
    ← Measure.map_map (measurable_slotAtH H) (measurable_runCode _), hu]

/-! ### Native realizations on any ground -/

theorem measurable_aslot {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (r : ObservedContinuation μ ℱ Unit (fun _ ↦ N) (fun _ ↦ n) (fun _ ↦ Fin p) (fun _ ↦ Fin q)
      (Fin m)) (H : ℝ≥0) :
    Measurable fun ω ↦ (r.records H ω () false).val.val 0 := by
  have hf : Measurable fun h : GroupClockHistories Unit (fun _ ↦ N) ↦ (h () false).val.val 0 :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply false).comp (measurable_pi_apply ()))))
  exact hf.comp ((r.measurable_records H).mono (ℱ.le H) le_rfl)

/-- **Every native realization at a constant command has the law of the first action slot of
any presented run with the same entering law** on a ground with the usual conditions. -/
theorem nativeGround_slot_law {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
    {prep : Measure (St N n p q)} (R : A961NativeCoding.NativeGround I prep)
    (adm : HSInstanceAdmission I) (inp : Fin N) {z : ℝ} (hz : 0 ≤ z)
    (hin : ∀ᵐ ω ∂(R.μ), ∀ t i, R.E.observed.input t ω () i = choiceInput inp I.sensed z i)
    {Ω₂ : Type*} [MeasurableSpace Ω₂] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {ℱ₂ : Filtration ℝ≥0 ‹MeasurableSpace Ω₂›} [ℱ₂.IsRightContinuous]
    {B₂ : Fin m → ℝ≥0 → Ω₂ → ℝ} {hB₂ : BrownianFiltration μ₂ ℱ₂ B₂}
    (hnull₂ : ∀ s : Set Ω₂, μ₂ s = 0 → MeasurableSet[ℱ₂ 0] s)
    (E₂ : CompleteExperiment (A := Unit) (N := fun _ ↦ N) (n := fun _ ↦ n) (V := fun _ ↦ Fin p)
      (Λ := fun _ ↦ Fin q) hB₂)
    (hP₂ : Presented (fun _ ↦ I) E₂ (choicePres I inp hz) (fun _ ↦ ()))
    (hent₂ : μ₂.map (fun ω ↦ (primitives E₂ (fun _ ↦ ()) ω).1) = prep.map enterOf) (H : ℝ≥0) :
    R.μ.map (fun ω ↦ (R.E.observed.records H ω () false).val.val 0) =
      μ₂.map (fun ω ↦ (E₂.observed.records H ω () false).val.val 0) := by
  set L := lift R.E
  have hP₁ : Presented (fun _ ↦ I) L (choicePres I inp hz) (fun _ ↦ ()) :=
    { member := fun _ ↦ R.member
      floor := floorOnly_lift R.E R.floor
      zeta := measurable_const
      input := by
        change ∀ᵐ ω ∂(R.μ), _
        filter_upwards [hin] with ω hω _ t _
        funext u i
        cases u
        exact hω t i }
  have hstart : R.μ.completion.map (fun ω ↦ L.observed.path () 0 ω) = prep := by
    rw [show (fun ω ↦ L.observed.path () 0 ω) =
      fun ω ↦ R.E.observed.path () 0 (ofCompl R.μ ω) from rfl,
      map_completion_eq' ((R.E.observed.adapted () 0).measurable.mono (R.ℱ.le 0) le_rfl), R.start]
  have hent₁ := map_primitives_enter L (fun ω c ↦ R.release ω c) (fun ω i ↦ R.pulse ω i) hstart
  have h := slot_law_eq_of_presented I adm (choicePres I inp hz) aug_null hnull₂ L E₂ hP₁ hP₂
    (hent₁.trans hent₂.symm) H
  rw [← h]
  exact (map_completion_eq' (measurable_aslot R.E.observed H)).symm

end
end MindFormal.A1067NativeFlowKernel
