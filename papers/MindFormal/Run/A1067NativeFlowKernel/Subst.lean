/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1067NativeFlowKernel.Sched
import MindFormal.Tools.A1067NativeFlowKernel.Glue
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **The flow at random parameters** (P3-61 C.2: "approximating stopping times from above and
using (C3) verifies the version used at a random native event"). Along a random schedule and from
a start known at time `0`, the localized equation reads a predictable mode. Two such solutions
with the same labels obey the flow's moment bound with the random parameter gap. When the start
and the schedule take finitely many values, the solution is, almost surely, the flow's solution
at its own parameter: on the start's finitely many events known at time `0` the flow's solutions
are glued, and until the first time the random schedule departs from a fixed one the two
equations coincide. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory Set Filter GroupsWorld ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open scoped NNReal ENNReal Topology

variable {N n p q m k : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)
  (inp : InputFamily N) (H ρ U R : ℝ≥0)

/-- The parameter path of a random schedule at a stimulus: the input and the schedule's mode. -/
def rpar (z : ℝ) (S : RSched ℱ H k N) : ℝ≥0 × Ω → (Fin N → ℝ) × (Fin N → ℝ) :=
  fun x ↦ (inp.u z x.1, S.mode ρ x)

theorem measurable_rpar (z : ℝ) (S : RSched ℱ H k N) :
    Measurable[ℱ.predictable] (rpar inp H ρ z S) :=
  ((inp.meas z).comp predictable_fst).prodMk (S.measurable_mode ρ)

/-- **The localized coefficients along a random schedule.** -/
def rCoeff (z : ℝ) (S : RSched ℱ H k N) : LipschitzCoeff ℱ (Idx N n p q) (Fin m) :=
  locCoeff I hI U R (rpar inp H ρ z S) (measurable_rpar inp H ρ z S)

/-- The flow parameter of a random schedule from a random start. -/
def rθ {H : ℝ≥0} (s : Ω → St N n p q) (z : ℝ) (S : RSched ℱ H k N) (ω : Ω) : Par N n p q k :=
  mkPar (s ω) z (S.times ω)

theorem rpar_eq_flowPar (z : ℝ) (S : RSched ℱ H k N) (s : Ω → St N n p q) (u : ℝ≥0)
    (ω ω' : Ω) :
    rpar inp H ρ z S (u, ω) = flowPar inp H ρ (S.label ω) (rθ s z S ω) (u, ω') := rfl

theorem flowStart_rθ (s : Ω → St N n p q) (z : ℝ) (S : RSched ℱ H k N) (ω ω' : Ω) :
    flowStart R (rθ s z S ω) ω' = clampBox R (s ω) := rfl

/-! ### Rounding the start -/

/-- Rounding a state down to the dyadic grid of mesh `2⁻ˡ`. -/
def roundSt (l : ℕ) (x : St N n p q) : St N n p q := fun c ↦ (⌊x c * 2 ^ l⌋ : ℝ) / 2 ^ l

theorem dist_roundSt_le (l : ℕ) (x : St N n p q) : dist (roundSt l x) x ≤ (2 ^ l)⁻¹ := by
  refine (dist_pi_le_iff (by positivity)).mpr fun c ↦ ?_
  rw [Real.dist_eq]
  have h2 : (0 : ℝ) < 2 ^ l := by positivity
  have h1 := Int.floor_le (x c * 2 ^ l)
  have h3 := Int.lt_floor_add_one (x c * 2 ^ l)
  have he : (⌊x c * 2 ^ l⌋ : ℝ) / 2 ^ l - x c = ((⌊x c * 2 ^ l⌋ : ℝ) - x c * 2 ^ l) / 2 ^ l := by
    field_simp
  simp only [roundSt]
  rw [he, abs_div, abs_of_pos h2, div_le_iff₀ h2, inv_mul_cancel₀ h2.ne', abs_le]
  constructor <;> linarith

theorem measurable_roundSt (l : ℕ) : Measurable (roundSt (N := N) (n := n) (p := p) (q := q) l) :=
  measurable_pi_iff.mpr fun c ↦ (measurable_from_top.comp
    (Int.measurable_floor.comp ((measurable_pi_apply c).mul_const _))).div_const _

theorem finite_range_roundSt_clamp (l : ℕ) (R : ℝ≥0) :
    (range fun x : St N n p q ↦ roundSt l (clampBox R x)).Finite := by
  set M : ℤ := ⌈(R : ℝ) * 2 ^ l⌉
  refine (Set.Finite.pi (t := fun _ : Idx N n p q ↦ (fun j : ℤ ↦ (j : ℝ) / 2 ^ l) '' Icc (-M) M)
    fun _ ↦ (finite_Icc _ _).image _).subset ?_
  rintro _ ⟨x, rfl⟩
  simp only [Set.mem_pi]
  intro c _
  refine ⟨⌊clampBox R x c * 2 ^ l⌋, ?_, rfl⟩
  have hb1 : -(R : ℝ) ≤ clampBox R x c := le_max_left _ _
  have hb2 : clampBox R x c ≤ R := max_le (by simp) (min_le_left _ _)
  have h2 : (0 : ℝ) < 2 ^ l := by positivity
  constructor
  · rw [Int.le_floor]
    push_cast
    have := Int.le_ceil ((R : ℝ) * 2 ^ l)
    nlinarith
  · exact (Int.floor_le_ceil _).trans (Int.ceil_mono (by nlinarith))

/-! ### The moment bound at random parameters -/

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The size of the data at random parameters, as a multiple of the mean parameter gap. -/
theorem stabData_rflow_le (m' : ℕ) (w : Ω → Fin k → Fin N) (θ θ' : Ω → Par N n p q k) :
    stabData 2 H m' (Idx N n p q) (Fin m) μ (fun ω ↦ flowStart R (θ ω) ω)
      (fun ω ↦ flowStart R (θ' ω) ω)
      (fun x ↦ flowGap I hI inp H ρ U R (w x.2) (θ x.2) (θ' x.2) x)
      (fun x ↦ flowGap I hI inp H ρ U R (w x.2) (θ x.2) (θ' x.2) x) ≤
        flowDataConst (k := k) I hI inp H U R m' *
          ∫⁻ ω, ENNReal.ofReal ‖θ ω - θ' ω‖ ^ (m' + 1) ∂μ := by
  set e : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ‖θ ω - θ' ω‖
  set c₁ : ℝ≥0∞ := (mapLip I hI U R : ℝ≥0∞) * ((inp.lip : ℝ≥0∞) * H + 2 * k)
  have hx : ∀ ω, ‖flowStart (Ω := Ω) R (θ ω) ω - flowStart R (θ' ω) ω‖ₑ ^
      ((2 * m' + 2 : ℕ) : ℝ) ≤ (2 * R) ^ (m' + 1) * e ω ^ (m' + 1) := fun ω ↦ by
    rw [ENNReal.rpow_natCast, show 2 * m' + 2 = 2 * (m' + 1) by ring]
    exact pow_le_of_le_le (enorm_flowStart_sub_le R (θ ω) (θ' ω) ω).2
      (enorm_flowStart_sub_le R (θ ω) (θ' ω) ω).1 _
  have hb : ∀ ω, (∫⁻ u in Ioc 0 H, flowGap (Ω := Ω) I hI inp H ρ U R (w ω) (θ ω) (θ' ω) (u, ω)
      ∂timeMeasure) ^ ((2 * m' + 2 : ℕ) : ℝ) ≤
        ((2 * mapBound I hI U R * H) ^ (m' + 1) * c₁ ^ (m' + 1)) * e ω ^ (m' + 1) := fun ω ↦ by
    rw [ENNReal.rpow_natCast, show 2 * m' + 2 = 2 * (m' + 1) by ring, mul_assoc, ← mul_pow]
    exact pow_le_of_le_le (lintegral_flowGap_le_two I hI inp H ρ U R (w ω) (θ ω) (θ' ω) ω)
      (lintegral_flowGap_le I hI inp H ρ U R (w ω) (θ ω) (θ' ω) ω) _
  have hσ : ∀ ω, (∫⁻ u in Ioc 0 H, flowGap (Ω := Ω) I hI inp H ρ U R (w ω) (θ ω) (θ' ω) (u, ω) ^ 2
      ∂timeMeasure) ^ (m' + 1) ≤ (2 * mapBound I hI U R * c₁) ^ (m' + 1) * e ω ^ (m' + 1) :=
    fun ω ↦ by
      rw [← mul_pow, mul_assoc]
      exact pow_le_pow_left₀ bot_le
        (lintegral_flowGap_sq_le I hI inp H ρ U R (w ω) (θ ω) (θ' ω) ω) _
  have hfin1 : (2 * (R : ℝ≥0∞)) ^ (m' + 1) ≠ ∞ := ENNReal.pow_ne_top (by simp [ENNReal.mul_eq_top])
  have hfin2 : (2 * (mapBound I hI U R : ℝ≥0∞) * H) ^ (m' + 1) * c₁ ^ (m' + 1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp [ENNReal.mul_eq_top]))
      (ENNReal.pow_ne_top (by simp [c₁, ENNReal.mul_eq_top, ENNReal.add_eq_top]))
  have hfin3 : (2 * (mapBound I hI U R : ℝ≥0∞) * c₁) ^ (m' + 1) ≠ ∞ :=
    ENNReal.pow_ne_top (by simp [c₁, ENNReal.mul_eq_top, ENNReal.add_eq_top])
  unfold stabData flowDataConst
  rw [mul_assoc (stabKappa 2 m' _)]
  refine mul_le_mul' le_rfl ?_
  calc _ ≤ (2 * R) ^ (m' + 1) * ∫⁻ ω, e ω ^ (m' + 1) ∂μ +
        2 ^ (((2 * m' + 2 : ℕ) : ℝ) - 1) *
          (((2 * mapBound I hI U R * H) ^ (m' + 1) * c₁ ^ (m' + 1)) *
            ∫⁻ ω, e ω ^ (m' + 1) ∂μ) +
      Fintype.card (Idx N n p q) * (stabNoise m' (Fin m) *
        ((2 * mapBound I hI U R * c₁) ^ (m' + 1) * ∫⁻ ω, e ω ^ (m' + 1) ∂μ)) := by
        gcongr
        · exact (lintegral_mono hx).trans (lintegral_const_mul' _ _ hfin1).le
        · exact (lintegral_mono hb).trans (lintegral_const_mul' _ _ hfin2).le
        · exact (lintegral_mono hσ).trans (lintegral_const_mul' _ _ hfin3).le
    _ = _ := by simp only [c₁, mul_pow]; ring

variable {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

include hB hnull in
/-- **The moment bound at random parameters**: two solutions along random schedules with the
same labels, from starts known at time `0`, at the same stimulus, differ in the mean
`(2m' + 2)`-th power of their running maximum by at most the flow's constant times the mean
`(m' + 1)`-th power of the parameter gap. -/
theorem rflow_moment (m' : ℕ) (z : ℝ) (S S' : RSched ℱ H k N) (hl : S.label = S'.label)
    {s s' : Ω → St N n p q} (hs : StronglyMeasurable[ℱ 0] s) (hs' : StronglyMeasurable[ℱ 0] s')
    {W W' : ℝ≥0 → Ω → St N n p q}
    (hW : (rCoeff I hI inp H ρ U R z S).IsSolution (μ := μ) (T := H) B
      (PathReflection.floor mindFloor) (fun ω ↦ clampBox R (s ω)) W)
    (hW' : (rCoeff I hI inp H ρ U R z S').IsSolution (μ := μ) (T := H) B
      (PathReflection.floor mindFloor) (fun ω ↦ clampBox R (s' ω)) W') :
    ∫⁻ ω, (⨆ r ≤ H, ‖W r ω - W' r ω‖ₑ) ^ ((2 * m' + 2 : ℕ) : ℝ) ∂μ ≤
      flowDataConst (k := k) I hI inp H U R m' * flowExp I hI H U R m' *
        ∫⁻ ω, ENNReal.ofReal ‖rθ s z S ω - rθ s' z S' ω‖ ^ (m' + 1) ∂μ := by
  obtain ⟨hc, ha, hZ2, heq⟩ := hW
  obtain ⟨hc', ha', hZ2', heq'⟩ := hW'
  set c := rCoeff (ℱ := ℱ) I hI inp H ρ U R z S
  set c' := rCoeff (ℱ := ℱ) I hI inp H ρ U R z S'
  set X := hZ2.toLp (fun x : ℝ≥0 × Ω ↦ W x.1 x.2)
  set X' := hZ2'.toLp (fun x : ℝ≥0 × Ω ↦ W' x.1 x.2)
  set refl := PathReflection.floor (mindFloor (C := Fin N) (n := n) (T := Fin p) (Λ := Fin q))
  set x₀ : Ω → St N n p q := fun ω ↦ clampBox R (s ω)
  set x₀' : Ω → St N n p q := fun ω ↦ clampBox R (s' ω)
  have hx₀ : StronglyMeasurable[ℱ 0] x₀ :=
    (clampBox_lipschitz R).continuous.comp_stronglyMeasurable hs
  have hx₀' : StronglyMeasurable[ℱ 0] x₀' :=
    (clampBox_lipschitz R).continuous.comp_stronglyMeasurable hs'
  have hZp : StronglyMeasurable[ℱ.predictable] fun x : ℝ≥0 × Ω ↦ W x.1 x.2 :=
    ha.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hc ω).continuousWithinAt
  have hZp' : StronglyMeasurable[ℱ.predictable] fun x : ℝ≥0 × Ω ↦ W' x.1 x.2 :=
    ha'.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hc' ω).continuousWithinAt
  have hX : X =ᵐ[predMeasure ℱ μ H] fun x ↦ c.solPath B refl x₀ X x.1 x.2 :=
    hZ2.coeFn_toLp.trans (ae_predMeasure_of_ae hZp
      (c.stronglyMeasurable_solPath hB refl hnull hx₀ X) heq)
  have hX' : X' =ᵐ[predMeasure ℱ μ H] fun x ↦ c'.solPath B refl x₀' X' x.1 x.2 :=
    hZ2'.coeFn_toLp.trans (ae_predMeasure_of_ae hZp'
      (c'.stronglyMeasurable_solPath hB refl hnull hx₀' X') heq')
  have hcongr : ∫⁻ ω, (⨆ r ≤ H, ‖W r ω - W' r ω‖ₑ) ^ ((2 * m' + 2 : ℕ) : ℝ) ∂μ =
      ∫⁻ ω, (⨆ r ≤ H, ‖c.solPath B refl x₀ X r ω -
        c'.solPath B refl x₀' X' r ω‖ₑ) ^ ((2 * m' + 2 : ℕ) : ℝ) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [heq, heq'] with ω h1 h2
    congr 1
    refine iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
    exact congrArg (fun v ↦ ‖v‖ₑ) (congrArg₂ (· - ·) (h1 r) (h2 r))
  have hR₀ : ∀ (s'' : Ω → St N n p q) ω, ‖clampBox R (s'' ω)‖ₑ ≤ R := fun s'' ω ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.mp (clampBox_mem R _))
  have hfin := lintegral_iSup_solPath_sub_lt_top (c := c) (c' := c') hB refl hnull
    (K := mapBound I hI U R) (fun z x ↦ locCoeff_drift_le I hI z x)
    (fun z x i j ↦ locCoeff_amp_le I hI z x i j) (fun z x ↦ locCoeff_drift_le I hI z x)
    (fun z x i j ↦ locCoeff_amp_le I hI z x i j) hx₀ (hR₀ s) (hR₀ s') X X' m'
  have hgap := locCoeff_gap (ℱ := ℱ) I hI (U := U) (R := R)
    (hpar := measurable_rpar inp H ρ z S) (hpar' := measurable_rpar inp H ρ z S')
  have hδ : (fun x ↦ min (2 * (mapBound I hI U R : ℝ≥0∞)) (mapLip I hI U R *
      ‖rpar inp H ρ z S x - rpar inp H ρ z S' x‖ₑ)) = fun x ↦ flowGap I hI inp H ρ U R
        (S.label x.2) (rθ s z S x.2) (rθ s' z S' x.2) x := by
    funext x
    simp only [flowGap]
    rw [rpar_eq_flowPar inp H ρ z S s x.1 x.2 x.2, rpar_eq_flowPar inp H ρ z S' s' x.1 x.2 x.2,
      ← hl]
  rw [hδ] at hgap
  have hmδ : Measurable fun x : ℝ≥0 × Ω ↦ flowGap I hI inp H ρ U R
      (S.label x.2) (rθ s z S x.2) (rθ s' z S' x.2) x := by
    rw [← hδ]
    exact measurable_const.min (measurable_const.mul
      (((measurable_rpar inp H ρ z S).mono ℱ.predictable_le_prod le_rfl).sub
        ((measurable_rpar inp H ρ z S').mono ℱ.predictable_le_prod le_rfl)).enorm)
  have hst := stab_bound hB refl hnull hgap hmδ hx₀ hx₀' X X' hX hX' m' hfin
  rw [hcongr]
  refine hst.trans ?_
  have hd := stabData_rflow_le (μ := μ) I hI inp H ρ U R m' (fun ω ↦ S.label ω)
    (rθ s z S) (rθ s' z S')
  calc stabData refl.lip H m' (Idx N n p q) (Fin m) μ x₀ x₀'
        (fun x ↦ flowGap I hI inp H ρ U R (S.label x.2) (rθ s z S x.2) (rθ s' z S' x.2) x)
        (fun x ↦ flowGap I hI inp H ρ U R (S.label x.2) (rθ s z S x.2) (rθ s' z S' x.2) x) *
        ENNReal.ofReal (Real.exp ((stabRate refl.lip (mapLip I hI U R) H m'
          (Idx N n p q) (Fin m)).toNNReal * H))
      ≤ (flowDataConst (k := k) I hI inp H U R m' *
          ∫⁻ ω, ENNReal.ofReal ‖rθ s z S ω - rθ s' z S' ω‖ ^ (m' + 1) ∂μ) *
          flowExp I hI H U R m' := mul_le_mul' hd le_rfl
    _ = _ := by ring

/-! ### The first departure from a fixed schedule -/

open Classical in
/-- **The first departure** of a random schedule from fixed labels `w` and times `d`: the
earliest time at which some focus differs in time or label (`⊤` when none does). -/
def RSched.depart {H : ℝ≥0} (S : RSched ℱ H k N) (w : Fin k → Fin N) (d : Fin k → ℝ≥0)
    (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ j, if S.time j ω = d j ∧ S.label ω j = w j then ⊤
    else ((min (S.time j ω) (d j) : ℝ≥0) : WithTop ℝ≥0)

theorem RSched.depart_eq_top {H : ℝ≥0} (S : RSched ℱ H k N) {ω : Ω} :
    S.depart (S.label ω) (fun j ↦ S.time j ω) ω = ⊤ := by
  simp [RSched.depart]

theorem RSched.isStoppingTime_depart {H : ℝ≥0} (S : RSched ℱ H k N) (w : Fin k → Fin N)
    (d : Fin k → ℝ≥0) : IsStoppingTime ℱ (S.depart w d) := by
  classical
  intro t
  have he : {ω | S.depart w d ω ≤ t} = ⋃ j, ({ω | S.time j ω = d j ∧ S.label ω j = w j}ᶜ ∩
      {ω | min (S.time j ω) (d j) ≤ t}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_compl_iff, RSched.depart]
    rw [← Finset.inf_univ_eq_iInf, Finset.inf_le_iff (WithTop.coe_lt_top t)]
    simp only [Finset.mem_univ, true_and]
    refine exists_congr fun j ↦ ?_
    split_ifs with hm
    · constructor
      · intro h
        exact absurd (top_le_iff.mp h) (WithTop.coe_ne_top (a := t))
      · rintro ⟨h, _⟩
        exact absurd hm h
    · simp only [hm, not_false_eq_true, true_and]
      norm_cast
  rw [he]
  refine MeasurableSet.iUnion fun j ↦ ?_
  by_cases hdt : d j ≤ t
  · have h2 : {ω | min (S.time j ω) (d j) ≤ t} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (min_le_right _ _).trans hdt
    rw [h2, inter_univ]
    refine MeasurableSet.compl ?_
    have he2 : {ω | S.time j ω = d j ∧ S.label ω j = w j} =
        ({ω | S.label ω j = w j} ∩ {ω | S.time j ω ≤ d j}) ∩
          {ω | (S.time j ω : WithTop ℝ≥0) = (d j : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, WithTop.coe_eq_coe]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h2, h1.le⟩, h1⟩
      · rintro ⟨⟨h2, _⟩, h1⟩
        exact ⟨h1, h2⟩
    rw [he2]
    exact ℱ.mono hdt _ ((S.known j (w j) (d j)).inter ((S.stopping j).measurableSet_eq (d j)))
  · push Not at hdt
    have he3 : {ω | S.time j ω = d j ∧ S.label ω j = w j}ᶜ ∩
        {ω | min (S.time j ω) (d j) ≤ t} = {ω | (S.time j ω : WithTop ℝ≥0) ≤ t} := by
      ext ω
      simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, min_le_iff, WithTop.coe_le_coe]
      constructor
      · rintro ⟨_, h | h⟩
        · exact h
        · exact absurd h (not_le.mpr hdt)
      · intro h
        refine ⟨fun hm ↦ ?_, Or.inl h⟩
        rw [hm.1] at h
        exact absurd h (not_le.mpr hdt)
    rw [he3]
    exact S.stopping j t

/-- **Before its first departure, a random schedule attends as the fixed one.** -/
theorem RSched.mode_eq_of_le_depart {H : ℝ≥0} (ρ : ℝ≥0) (S : RSched ℱ H k N)
    {w : Fin k → Fin N} {d : Fin k → ℝ≥0} (hd : ∀ j, d j ≤ H) {u : ℝ≥0} {ω : Ω}
    (hu : (u : WithTop ℝ≥0) ≤ S.depart w d ω) :
    S.mode ρ (u, ω) = schedMode H ρ w (fun j ↦ (d j : ℝ)) u := by
  classical
  have hj : ∀ j, (S.time j ω = d j ∧ S.label ω j = w j) ∨ (u ≤ S.time j ω ∧ u ≤ d j) := by
    intro j
    by_cases hm : S.time j ω = d j ∧ S.label ω j = w j
    · exact Or.inl hm
    · right
      have h1 : S.depart w d ω ≤ ((min (S.time j ω) (d j) : ℝ≥0) : WithTop ℝ≥0) := by
        refine (iInf_le _ j).trans ?_
        simp [hm]
      have h3 : u ≤ min (S.time j ω) (d j) := by exact_mod_cast hu.trans h1
      exact ⟨h3.trans (min_le_left _ _), h3.trans (min_le_right _ _)⟩
  have hp1 : ∀ j, pulse H ρ (S.times ω j) = Ioc (S.time j ω) (S.time j ω + ρ) := fun j ↦ by
    simp only [pulse, RSched.times, pulseStart_of_le (S.time_le j ω)]
  have hp2 : ∀ j, pulse H ρ (d j : ℝ) = Ioc (d j) (d j + ρ) := fun j ↦ by
    simp only [pulse, pulseStart_of_le (hd j)]
  have hiff : ∀ i, (∃ j, S.label ω j = i ∧ u ∈ Ioc (S.time j ω) (S.time j ω + ρ)) ↔
      ∃ j, w j = i ∧ u ∈ Ioc (d j) (d j + ρ) := by
    intro i
    constructor
    · rintro ⟨j, hl, hr⟩
      rcases hj j with ⟨ht, hlw⟩ | ⟨h1, _⟩
      · exact ⟨j, hlw ▸ hl, ht ▸ hr⟩
      · exact absurd hr.1 (not_lt.mpr h1)
    · rintro ⟨j, hl, hr⟩
      rcases hj j with ⟨ht, hlw⟩ | ⟨_, h2⟩
      · exact ⟨j, hlw.trans hl, ht.symm ▸ hr⟩
      · exact absurd hr.1 (not_lt.mpr h2)
  funext i
  simp only [RSched.mode, schedMode, hp1, hp2, hiff]

/-! ### Finitely many values -/

include hB hnull in
/-- **At finitely many values the solution is the flow's.** Along a random schedule whose times
take finitely many values, from a start known at time `0` with finitely many values, the
solution is almost surely the flow's solution at its own parameter and labels. -/
theorem rsol_eq_flowSol_fin (z : ℝ) (S : RSched ℱ H k N) {s : Ω → St N n p q}
    (hsF : (range s).Finite) (hs : ∀ a, MeasurableSet[ℱ 0] {ω | s ω = a})
    (hSF : ∀ j, (range (S.time j)).Finite) {W : ℝ≥0 → Ω → St N n p q}
    (hW : (rCoeff I hI inp H ρ U R z S).IsSolution (μ := μ) (T := H) B
      (PathReflection.floor mindFloor) (fun ω ↦ clampBox R (s ω)) W) :
    ∀ᵐ ω ∂μ, ∀ t, W t ω = flowSol I hI inp H ρ U R hB hnull (S.label ω) (rθ s z S ω) t ω := by
  classical
  set D : Finset (Fin k → ℝ≥0) := Fintype.piFinset fun j ↦ (hSF j).toFinset
  have key : ∀ w : Fin k → Fin N, ∀ d : Fin k → ℝ≥0, (∀ j, d j ≤ H) →
      ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ S.depart w d ω →
        W t ω = flowSol I hI inp H ρ U R hB hnull w (mkPar (s ω) z (fun j ↦ (d j : ℝ))) t ω := by
    intro w d hd
    set c' := flowCoeff (ℱ := ℱ) I hI inp H ρ U R w (mkPar 0 z (fun j ↦ (d j : ℝ)))
    have hU : c'.IsSolution (μ := μ) (T := H) B (PathReflection.floor mindFloor)
        (fun ω ↦ clampBox R (s ω)) (fun t ω ↦ flowSol I hI inp H ρ U R hB hnull w
          (mkPar (s ω) z (fun j ↦ (d j : ℝ))) t ω) :=
      isSolution_glue_fin hB c' _ hsF.toFinset s
        (fun ω ↦ hsF.mem_toFinset.mpr (mem_range_self ω)) hs
        (x := fun a _ ↦ clampBox R a)
        (Z := fun a ↦ flowSol I hI inp H ρ U R hB hnull w (mkPar a z (fun j ↦ (d j : ℝ))))
        fun a _ ↦ flowSol_spec I hI inp H ρ U R hB hnull w (mkPar a z (fun j ↦ (d j : ℝ)))
    refine LipschitzCoeff.eq_of_agree_until hB (S.isStoppingTime_depart w d) hnull _ _ c' hW hU
      (.of_forall fun ω u _ hu ↦ ?_)
    have hm := S.mode_eq_of_le_depart ρ hd hu
    have hp : rpar inp H ρ z S (u, ω) =
        flowPar inp H ρ w (mkPar (0 : St N n p q) z (fun j ↦ (d j : ℝ))) (u, ω) := by
      rw [Prod.ext_iff]
      exact ⟨rfl, hm⟩
    simp only [rCoeff, c', flowCoeff, locCoeff, hp]
    exact ⟨trivial, trivial⟩
  have hall := ae_all_iff.mpr fun x : ((Finset.univ : Finset (Fin k → Fin N)) ×ˢ D) ↦
    key x.1.1 x.1.2 fun j ↦ by
      have hx := (Finset.mem_product.mp x.2).2
      rw [Fintype.mem_piFinset] at hx
      obtain ⟨ω, hω⟩ := (hSF j).mem_toFinset.mp (hx j)
      exact hω ▸ S.time_le j ω
  filter_upwards [hall] with ω hω t
  have hmem : (S.label ω, fun j ↦ S.time j ω) ∈ (Finset.univ : Finset (Fin k → Fin N)) ×ˢ D :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun j ↦
      (hSF j).mem_toFinset.mpr (mem_range_self ω)⟩
  have h := hω ⟨_, hmem⟩ t (by rw [S.depart_eq_top]; exact le_top)
  exact h

/-! ### The limit -/

theorem dist_round_times_le {H : ℝ≥0} (S : RSched ℱ H k N) (l : ℕ) (ω : Ω) :
    dist ((S.round l).times ω) (S.times ω) ≤ (2 ^ l)⁻¹ := by
  refine (dist_pi_le_iff (by positivity)).mpr fun j ↦ ?_
  rw [Real.dist_eq, abs_le]
  have h1 := le_dyUp l (S.time_le j ω)
  have h2 := dyUp_le_add H l (S.time j ω)
  have h1' : (S.time j ω : ℝ) ≤ dyUp H l (S.time j ω) := by exact_mod_cast h1
  simp only [RSched.times, RSched.round_time]
  constructor <;> linarith [inv_pos.mpr (show (0 : ℝ) < 2 ^ l by positivity)]

include hB hnull in
/-- **The solution along a random schedule is the flow's version at its random parameter**
(P3-61 C.2, the restart property). Along a random schedule, from a start known at time `0`, the
solution's path on `[0, H]` is almost surely the flow's continuous version at the clamped start,
the stimulus and the schedule's times, read at the schedule's labels. -/
theorem rsol_eq_version
    {Y : (Fin k → Fin N) → Par N n p q k → Ω → C(HorizonTime (H : ℝ), St N n p q)}
    (hY : ∀ w θ, Y w θ =ᵐ[μ] pathOn H (flowSol I hI inp H ρ U R hB hnull w θ)
      (flowSol_spec I hI inp H ρ U R hB hnull w θ).1)
    (hYc : ∀ w ω, Continuous fun θ ↦ Y w θ ω)
    (z : ℝ) (S : RSched ℱ H k N) {s : Ω → St N n p q} (hs : StronglyMeasurable[ℱ 0] s)
    {W : ℝ≥0 → Ω → St N n p q}
    (hW : (rCoeff I hI inp H ρ U R z S).IsSolution (μ := μ) (T := H) B
      (PathReflection.floor mindFloor) (fun ω ↦ clampBox R (s ω)) W) :
    ∀ᵐ ω ∂μ, pathOn H W hW.1 ω = Y (S.label ω) (rθ (fun ω ↦ clampBox R (s ω)) z S ω) ω := by
  classical
  set sR : Ω → St N n p q := fun ω ↦ clampBox R (s ω)
  have hsR : StronglyMeasurable[ℱ 0] sR :=
    (clampBox_lipschitz R).continuous.comp_stronglyMeasurable hs
  have hclamp : ∀ x : St N n p q, clampBox R (clampBox R x) = clampBox R x :=
    fun x ↦ clampBox_of_mem (clampBox_mem R x)
  have hW' : (rCoeff I hI inp H ρ U R z S).IsSolution (μ := μ) (T := H) B
      (PathReflection.floor mindFloor) (fun ω ↦ clampBox R (sR ω)) W := by
    simpa only [sR, hclamp] using hW
  set sl : ℕ → Ω → St N n p q := fun l ω ↦ roundSt l (sR ω)
  have hslm : ∀ l, Measurable[ℱ 0] (sl l) := fun l ↦ (measurable_roundSt l).comp hsR.measurable
  have hslF : ∀ l, (range (sl l)).Finite := fun l ↦
    (finite_range_roundSt_clamp l R).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨s ω, rfl⟩)
  have hsl : ∀ l a, MeasurableSet[ℱ 0] {ω | sl l ω = a} := fun l a ↦
    hslm l (measurableSet_singleton a)
  have hSF : ∀ l j, (range ((S.round l).time j)).Finite := fun l j ↦
    (finite_range_dyUp H l).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨_, rfl⟩)
  have hx0 : ∀ l, StronglyMeasurable[ℱ 0] (fun ω ↦ clampBox R (sl l ω)) := fun l ↦
    (clampBox_lipschitz R).continuous.comp_stronglyMeasurable (hslm l).stronglyMeasurable
  have hex : ∀ l, ∃ Wl : ℝ≥0 → Ω → St N n p q,
      (rCoeff I hI inp H ρ U R z (S.round l)).IsSolution (μ := μ) (T := H) B
        (PathReflection.floor mindFloor) (fun ω ↦ clampBox R (sl l ω)) Wl := fun l ↦
    ((rCoeff (ℱ := ℱ) I hI inp H ρ U R z (S.round l)).exists_unique_solution hB _ hnull (hx0 l)
      (MemLp.of_bound ((hx0 l).mono (ℱ.le 0)).aestronglyMeasurable R
        (.of_forall fun ω ↦ mem_closedBall_zero_iff.mp (clampBox_mem R _)))).imp fun _ h ↦ h.1
  choose Wl hWl using hex
  -- each rounded solution is the flow's version at its own parameter
  have hver : ∀ l, ∀ᵐ ω ∂μ, pathOn H (Wl l) (hWl l).1 ω =
      Y (S.label ω) (rθ (sl l) z (S.round l) ω) ω := by
    intro l
    have hfin := rsol_eq_flowSol_fin I hI inp H ρ U R hB hnull z (S.round l) (hslF l) (hsl l)
      (hSF l) (hWl l)
    set T : Set ((Fin k → Fin N) × Par N n p q k) :=
      range fun ω ↦ (S.label ω, rθ (sl l) z (S.round l) ω)
    have hT : T.Finite := by
      refine ((Set.finite_univ.prod ((hslF l).prod (Set.Finite.pi fun j ↦ hSF l j))).image
        (fun x : (Fin k → Fin N) × St N n p q × (Fin k → ℝ≥0) ↦
          (x.1, mkPar x.2.1 z (fun j ↦ (x.2.2 j : ℝ))))).subset ?_
      rintro _ ⟨ω, rfl⟩
      exact ⟨(S.label ω, sl l ω, fun j ↦ (S.round l).time j ω),
        ⟨mem_univ _, mem_range_self ω, by simp⟩, rfl⟩
    have hall := (ae_ball_iff hT.countable).mpr fun x _ ↦ hY x.1 x.2
    filter_upwards [hall, hfin] with ω h1 h2
    rw [h1 _ (mem_range_self ω)]
    ext t
    simp only [pathOn, ContinuousMap.coe_mk]
    rw [h2]
    rfl
  -- the moments of the gaps
  set C : ℝ≥0∞ := flowDataConst (k := k) I hI inp H U R 0 * flowExp I hI H U R 0
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (flowDataConst_ne_top I hI inp H U R 0)
    ENNReal.ofReal_ne_top
  set K : ℝ := (Fintype.card (ParIdx N n p q k) : ℝ)
  have hgap : ∀ l ω, ‖rθ (sl l) z (S.round l) ω - rθ sR z S ω‖ ≤ K * (2 ^ l)⁻¹ := by
    intro l ω
    rw [← dist_eq_norm]
    refine (dist_mkPar_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine max_le (dist_roundSt_le l _) (max_le (by simp) (dist_round_times_le S l ω))
  set X : ℕ → Ω → ℝ≥0∞ := fun l ω ↦
    edist (pathOn H (Wl l) (hWl l).1 ω) (pathOn H W hW.1 ω) ^ ((2 * 0 + 2 : ℕ) : ℝ)
  have hXm : ∀ l, Measurable (X l) := fun l ↦
    ((measurable_pathOn H (hWl l).1 fun t ↦ ((hWl l).2.1 t).measurable.mono (ℱ.le t) le_rfl).edist
      (measurable_pathOn H hW.1 fun t ↦ (hW.2.1 t).measurable.mono (ℱ.le t) le_rfl)).pow_const _
  have hXi : ∀ l, ∫⁻ ω, X l ω ∂μ ≤ C * K.toNNReal * (2⁻¹ : ℝ≥0∞) ^ l := by
    intro l
    have hm := rflow_moment I hI inp H ρ U R hB hnull 0 z (S.round l) S rfl (hslm
        l).stronglyMeasurable
      hsR (hWl l) hW'
    simp only [X, edist_pathOn]
    refine hm.trans ?_
    change C * _ ≤ C * _ * _
    rw [mul_assoc C]
    refine mul_le_mul' le_rfl ?_
    calc ∫⁻ ω, ENNReal.ofReal ‖rθ (sl l) z (S.round l) ω - rθ sR z S ω‖ ^ (0 + 1) ∂μ
        ≤ ∫⁻ _ω, ENNReal.ofReal (K * (2 ^ l)⁻¹) ∂μ :=
          lintegral_mono fun ω ↦ by rw [pow_one]; exact ENNReal.ofReal_le_ofReal (hgap l ω)
      _ = K.toNNReal * (2⁻¹ : ℝ≥0∞) ^ l := by
          rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat, ENNReal.inv_pow]
          rfl
  have hsum : ∫⁻ ω, ∑' l, X l ω ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun l ↦ (hXm l).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hXi)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.coe_ne_top) ENNReal.ofNat_ne_top
  have hfinite := ae_lt_top (Measurable.tsum hXm) hsum
  filter_upwards [hfinite, ae_all_iff.mpr hver] with ω hω hvω
  -- the rounded paths converge to the path
  have hX0 : Tendsto (fun l ↦ X l ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hE0 : Tendsto (fun l ↦ edist (pathOn H (Wl l) (hWl l).1 ω) (pathOn H W hW.1 ω)) atTop
      (𝓝 0) := by
    have hc := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hX0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hc
    refine hc.congr fun l ↦ ?_
    simp only [Function.comp, X, ← ENNReal.rpow_mul]
    norm_num
  have h1 : Tendsto (fun l ↦ pathOn H (Wl l) (hWl l).1 ω) atTop (𝓝 (pathOn H W hW.1 ω)) :=
    tendsto_iff_edist_tendsto_0.mpr hE0
  -- the parameters converge
  have hθ : Tendsto (fun l ↦ rθ (sl l) z (S.round l) ω) atTop (𝓝 (rθ sR z S ω)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun l ↦ hgap l ω) ?_)
    have h := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
      (show (1 : ℝ) < 2 by norm_num))
    simpa using h.const_mul K
  have h2 : Tendsto (fun l ↦ Y (S.label ω) (rθ (sl l) z (S.round l) ω) ω) atTop
      (𝓝 (Y (S.label ω) (rθ sR z S ω) ω)) := ((hYc _ ω).tendsto _).comp hθ
  exact tendsto_nhds_unique (h1.congr hvω) h2

end
end MindFormal.A1067NativeFlowKernel
