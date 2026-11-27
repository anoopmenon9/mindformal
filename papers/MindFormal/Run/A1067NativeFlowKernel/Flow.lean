/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1067NativeFlowKernel.Schedule
import MindFormal.Tools.A1067NativeFlowKernel.Kolmogorov
import MindFormal.Tools.DeterministicItoGaussian
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **The localized flow of a mind along attention schedules** (P3-12 §1.1, P3-61 C.2). A parameter
is a start state, a stimulus and the `k` focus times of a schedule, one point of a Euclidean space;
with a word of `k` labels it fixes a localized equation: the mind's clamped coefficients read the
input of that stimulus and the schedule's attention mode, from the clamped start, reflected at the
activity floor. On every Brownian ground knowing its null sets at time `0` the equation has a
solution for each parameter, and at each even exponent `P = 2m + 2` the mean `P`-th power of the
running maximum of two solutions' gap is at most a constant times `|θ − θ'|^{m + 1}`. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open scoped NNReal ENNReal Topology

variable {N n p q m k : ℕ}

/-- The coordinates of a flow parameter: the start state, the stimulus and the focus times. -/
abbrev ParIdx (N n p q k : ℕ) := Idx N n p q ⊕ (Unit ⊕ Fin k)

/-- **The flow parameters**, a Euclidean space. -/
abbrev Par (N n p q k : ℕ) := EuclideanSpace ℝ (ParIdx N n p q k)

/-- The start state of a parameter. -/
def parS (θ : Par N n p q k) : St N n p q := fun c ↦ θ (Sum.inl c)

/-- The stimulus of a parameter. -/
def parZ (θ : Par N n p q k) : ℝ := θ (Sum.inr (Sum.inl ()))

/-- The focus times of a parameter. -/
def parT (θ : Par N n p q k) : Fin k → ℝ := fun j ↦ θ (Sum.inr (Sum.inr j))

theorem abs_par_sub_le (θ θ' : Par N n p q k) (i : ParIdx N n p q k) :
    |θ i - θ' i| ≤ ‖θ - θ'‖ := by
  have h := PiLp.norm_apply_le (θ - θ') i
  simpa [Real.norm_eq_abs] using h

theorem norm_parS_sub_le (θ θ' : Par N n p q k) : ‖parS θ - parS θ'‖ ≤ ‖θ - θ'‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun c ↦ by
    simpa [parS, Real.norm_eq_abs] using abs_par_sub_le θ θ' (Sum.inl c)

theorem abs_parZ_sub_le (θ θ' : Par N n p q k) : |parZ θ - parZ θ'| ≤ ‖θ - θ'‖ :=
  abs_par_sub_le θ θ' _

theorem abs_parT_sub_le (θ θ' : Par N n p q k) (j : Fin k) :
    |parT θ j - parT θ' j| ≤ ‖θ - θ'‖ :=
  abs_par_sub_le θ θ' _

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)
  (inp : InputFamily N) (H ρ U R : ℝ≥0)

/-- The parameter path of a flow parameter and a word: the stimulus's input and the schedule's
mode. -/
def flowPar (w : Fin k → Fin N) (θ : Par N n p q k) : ℝ≥0 × Ω → (Fin N → ℝ) × (Fin N → ℝ) :=
  fun z ↦ (inp.u (parZ θ) z.1, schedMode H ρ w (parT θ) z.1)

theorem measurable_flowPar (w : Fin k → Fin N) (θ : Par N n p q k) :
    Measurable[ℱ.predictable] (flowPar (Ω := Ω) inp H ρ w θ) :=
  ((inp.meas _).prodMk (measurable_schedMode H ρ w _)).comp predictable_fst

/-- **The flow's coefficient family** at a parameter and a word. -/
def flowCoeff (w : Fin k → Fin N) (θ : Par N n p q k) : LipschitzCoeff ℱ (Idx N n p q) (Fin m) :=
  locCoeff I hI U R (flowPar inp H ρ w θ) (measurable_flowPar inp H ρ w θ)

/-- The flow's start: the clamped parameter state. -/
def flowStart (θ : Par N n p q k) : Ω → St N n p q := fun _ ↦ clampBox R (parS θ)

theorem norm_flowPar_sub_le (w : Fin k → Fin N) (θ θ' : Par N n p q k) (z : ℝ≥0 × Ω) :
    ‖flowPar (Ω := Ω) inp H ρ w θ z - flowPar inp H ρ w θ' z‖ₑ ≤
      inp.lip * ENNReal.ofReal ‖θ - θ'‖ +
        ‖schedMode H ρ w (parT θ) z.1 - schedMode H ρ w (parT θ') z.1‖ₑ := by
  simp only [flowPar, Prod.mk_sub_mk]
  rw [← ofReal_norm, Prod.norm_def, ENNReal.ofReal_max]
  refine max_le (le_trans ?_ (le_add_right le_rfl)) (le_trans (by rw [ofReal_norm])
    (le_add_left le_rfl))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((inp.lipschitz _ _ _).trans
    (mul_le_mul_of_nonneg_left (abs_parZ_sub_le θ θ') (NNReal.coe_nonneg _)))

/-- The gap of the flow's coefficients at two parameters. -/
def flowGap (w : Fin k → Fin N) (θ θ' : Par N n p q k) (z : ℝ≥0 × Ω) : ℝ≥0∞ :=
  min (2 * mapBound I hI U R) (mapLip I hI U R *
    ‖flowPar (Ω := Ω) inp H ρ w θ z - flowPar inp H ρ w θ' z‖ₑ)

theorem flowGap_le_two (w : Fin k → Fin N) (θ θ' : Par N n p q k) (z : ℝ≥0 × Ω) :
    flowGap (Ω := Ω) I hI inp H ρ U R w θ θ' z ≤ 2 * mapBound I hI U R := min_le_left _ _

theorem measurable_flowPar' (w : Fin k → Fin N) (θ : Par N n p q k) :
    Measurable (flowPar (Ω := Ω) inp H ρ w θ) :=
  ((inp.meas _).prodMk (measurable_schedMode H ρ w _)).comp measurable_fst

theorem measurable_flowGap (w : Fin k → Fin N) (θ θ' : Par N n p q k) :
    Measurable (flowGap (Ω := Ω) I hI inp H ρ U R w θ θ') :=
  measurable_const.min (measurable_const.mul
    ((measurable_flowPar' inp H ρ w θ).sub (measurable_flowPar' inp H ρ w θ')).enorm)

/-- **The time integral of the flow's gap is at most a constant times the parameter gap.** -/
theorem lintegral_flowGap_le (w : Fin k → Fin N) (θ θ' : Par N n p q k) (ω : Ω) :
    ∫⁻ u in Ioc 0 H, flowGap (Ω := Ω) I hI inp H ρ U R w θ θ' (u, ω) ∂timeMeasure ≤
      mapLip I hI U R * (inp.lip * H + 2 * k) * ENNReal.ofReal ‖θ - θ'‖ := by
  calc ∫⁻ u in Ioc 0 H, flowGap (Ω := Ω) I hI inp H ρ U R w θ θ' (u, ω) ∂timeMeasure
      ≤ ∫⁻ u in Ioc 0 H, mapLip I hI U R * (inp.lip * ENNReal.ofReal ‖θ - θ'‖ +
          ‖schedMode H ρ w (parT θ) u - schedMode H ρ w (parT θ') u‖ₑ) ∂timeMeasure := by
        refine lintegral_mono fun u ↦ (min_le_right _ _).trans ?_
        gcongr
        exact norm_flowPar_sub_le inp H ρ w θ θ' (u, ω)
    _ = mapLip I hI U R * (inp.lip * ENNReal.ofReal ‖θ - θ'‖ * H +
          ∫⁻ u in Ioc 0 H, ‖schedMode H ρ w (parT θ) u - schedMode H ρ w (parT θ') u‖ₑ
            ∂timeMeasure) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left measurable_const,
          setLIntegral_const, timeMeasure_Ioc_zero]
    _ ≤ mapLip I hI U R * (inp.lip * ENNReal.ofReal ‖θ - θ'‖ * H +
          ∑ j : Fin k, 2 * ENNReal.ofReal ‖θ - θ'‖) := by
        gcongr
        refine (lintegral_schedMode_sub_le H ρ w _ _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        gcongr
        exact abs_parT_sub_le θ θ' j
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem lintegral_flowGap_le_two (w : Fin k → Fin N) (θ θ' : Par N n p q k) (ω : Ω) :
    ∫⁻ u in Ioc 0 H, flowGap (Ω := Ω) I hI inp H ρ U R w θ θ' (u, ω) ∂timeMeasure ≤
      2 * mapBound I hI U R * H := by
  refine (lintegral_mono fun u ↦ flowGap_le_two I hI inp H ρ U R w θ θ' (u, ω)).trans
    (le_of_eq ?_)
  rw [setLIntegral_const, timeMeasure_Ioc_zero]

theorem lintegral_flowGap_sq_le (w : Fin k → Fin N) (θ θ' : Par N n p q k) (ω : Ω) :
    ∫⁻ u in Ioc 0 H, flowGap (Ω := Ω) I hI inp H ρ U R w θ θ' (u, ω) ^ 2 ∂timeMeasure ≤
      2 * mapBound I hI U R * (mapLip I hI U R * (inp.lip * H + 2 * k) *
        ENNReal.ofReal ‖θ - θ'‖) := by
  calc ∫⁻ u in Ioc 0 H, flowGap (Ω := Ω) I hI inp H ρ U R w θ θ' (u, ω) ^ 2 ∂timeMeasure
      ≤ ∫⁻ u in Ioc 0 H, 2 * mapBound I hI U R *
          flowGap (Ω := Ω) I hI inp H ρ U R w θ θ' (u, ω) ∂timeMeasure := by
        refine lintegral_mono fun u ↦ ?_
        rw [sq]
        exact mul_le_mul' (flowGap_le_two I hI inp H ρ U R w θ θ' (u, ω)) le_rfl
    _ = 2 * mapBound I hI U R *
          ∫⁻ u in Ioc 0 H, flowGap (Ω := Ω) I hI inp H ρ U R w θ θ' (u, ω) ∂timeMeasure :=
        lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top])
    _ ≤ _ := by gcongr; exact lintegral_flowGap_le I hI inp H ρ U R w θ θ' ω

/-! ### Solutions and their moments -/

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Fin m → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

include hB hnull in
theorem exists_flowSol (w : Fin k → Fin N) (θ : Par N n p q k) :
    ∃ Z : ℝ≥0 → Ω → St N n p q, (flowCoeff (ℱ := ℱ) I hI inp H ρ U R w θ).IsSolution (μ := μ)
      (T := H) B (PathReflection.floor mindFloor) (flowStart R θ) Z :=
  ((flowCoeff (ℱ := ℱ) I hI inp H ρ U R w θ).exists_unique_solution hB
    (PathReflection.floor mindFloor) hnull stronglyMeasurable_const (memLp_const _)).imp
      fun _ h ↦ h.1

/-- **The flow's solution** at a parameter and a word, on the ground. -/
def flowSol (w : Fin k → Fin N) (θ : Par N n p q k) : ℝ≥0 → Ω → St N n p q :=
  (exists_flowSol I hI inp H ρ U R hB hnull w θ).choose

theorem flowSol_spec (w : Fin k → Fin N) (θ : Par N n p q k) :
    (flowCoeff (ℱ := ℱ) I hI inp H ρ U R w θ).IsSolution (μ := μ) (T := H) B
      (PathReflection.floor mindFloor) (flowStart R θ) (flowSol I hI inp H ρ U R hB hnull w θ) :=
  (exists_flowSol I hI inp H ρ U R hB hnull w θ).choose_spec

theorem enorm_flowStart_sub_le (θ θ' : Par N n p q k) (ω : Ω) :
    ‖flowStart (Ω := Ω) R θ ω - flowStart R θ' ω‖ₑ ≤ ENNReal.ofReal ‖θ - θ'‖ ∧
      ‖flowStart (Ω := Ω) R θ ω - flowStart R θ' ω‖ₑ ≤ 2 * R := by
  constructor
  · simp only [flowStart]
    rw [← edist_eq_enorm_sub]
    refine ((clampBox_lipschitz R).edist_le_mul _ _).trans ?_
    rw [ENNReal.coe_one, one_mul, edist_eq_enorm_sub, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_parS_sub_le θ θ')
  · rw [← ofReal_norm, show (2 : ℝ≥0∞) * R = ENNReal.ofReal (2 * R) by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]]
    refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
    have h1 := mem_closedBall_zero_iff.mp (clampBox_mem R (parS θ))
    have h2 := mem_closedBall_zero_iff.mp (clampBox_mem R (parS θ'))
    simp only [flowStart]
    linarith

theorem pow_le_of_le_le {x A B : ℝ≥0∞} (hA : x ≤ A) (hB : x ≤ B) (j : ℕ) :
    x ^ (2 * j) ≤ A ^ j * B ^ j := by
  rw [show 2 * j = j + j by ring, pow_add]
  exact mul_le_mul' (pow_le_pow_left₀ bot_le hA j) (pow_le_pow_left₀ bot_le hB j)

/-- The size of the data, as a multiple of the parameter gap. -/
def flowDataConst (m' : ℕ) : ℝ≥0∞ :=
  stabKappa 2 m' (Idx N n p q) * ((2 * R) ^ (m' + 1) +
    2 ^ (((2 * m' + 2 : ℕ) : ℝ) - 1) * ((2 * mapBound I hI U R * H) ^ (m' + 1) *
      (mapLip I hI U R * (inp.lip * H + 2 * k)) ^ (m' + 1)) +
    Fintype.card (Idx N n p q) * (stabNoise m' (Fin m) *
      (2 * mapBound I hI U R * (mapLip I hI U R * (inp.lip * H + 2 * k))) ^ (m' + 1)))

theorem stabData_flow_le (m' : ℕ) (w : Fin k → Fin N) (θ θ' : Par N n p q k) :
    stabData 2 H m' (Idx N n p q) (Fin m) μ (flowStart R θ) (flowStart R θ')
      (flowGap I hI inp H ρ U R w θ θ') (flowGap I hI inp H ρ U R w θ θ') ≤
        flowDataConst (k := k) I hI inp H U R m' * ENNReal.ofReal ‖θ - θ'‖ ^ (m' + 1) := by
  set e := ENNReal.ofReal ‖θ - θ'‖
  set c₁ : ℝ≥0∞ := (mapLip I hI U R : ℝ≥0∞) * ((inp.lip : ℝ≥0∞) * H + 2 * k)
  have hx : ∀ ω, ‖flowStart (Ω := Ω) R θ ω - flowStart R θ' ω‖ₑ ^ ((2 * m' + 2 : ℕ) : ℝ) ≤
      (2 * R) ^ (m' + 1) * e ^ (m' + 1) := fun ω ↦ by
    rw [ENNReal.rpow_natCast, show 2 * m' + 2 = 2 * (m' + 1) by ring]
    exact pow_le_of_le_le (enorm_flowStart_sub_le R θ θ' ω).2
      (enorm_flowStart_sub_le R θ θ' ω).1 _
  have hb : ∀ ω, (∫⁻ u in Ioc 0 H, flowGap (Ω := Ω) I hI inp H ρ U R w θ θ' (u, ω)
      ∂timeMeasure) ^ ((2 * m' + 2 : ℕ) : ℝ) ≤
        (2 * mapBound I hI U R * H) ^ (m' + 1) * (c₁ * e) ^ (m' + 1) := fun ω ↦ by
    rw [ENNReal.rpow_natCast, show 2 * m' + 2 = 2 * (m' + 1) by ring]
    exact pow_le_of_le_le (lintegral_flowGap_le_two I hI inp H ρ U R w θ θ' ω)
      (lintegral_flowGap_le I hI inp H ρ U R w θ θ' ω) _
  have hσ : ∀ ω, (∫⁻ u in Ioc 0 H, flowGap (Ω := Ω) I hI inp H ρ U R w θ θ' (u, ω) ^ 2
      ∂timeMeasure) ^ (m' + 1) ≤ (2 * mapBound I hI U R * (c₁ * e)) ^ (m' + 1) := fun ω ↦
    pow_le_pow_left₀ bot_le (lintegral_flowGap_sq_le I hI inp H ρ U R w θ θ' ω) _
  unfold stabData flowDataConst
  rw [mul_assoc (stabKappa 2 m' _)]
  refine mul_le_mul' le_rfl ?_
  calc _ ≤ (2 * R) ^ (m' + 1) * e ^ (m' + 1) + 2 ^ (((2 * m' + 2 : ℕ) : ℝ) - 1) *
        ((2 * mapBound I hI U R * H) ^ (m' + 1) * (c₁ * e) ^ (m' + 1)) +
      Fintype.card (Idx N n p q) * (stabNoise m' (Fin m) *
        (2 * mapBound I hI U R * (c₁ * e)) ^ (m' + 1)) := by
        gcongr
        · exact (lintegral_mono hx).trans (by rw [lintegral_const, measure_univ, mul_one])
        · exact (lintegral_mono hb).trans (by rw [lintegral_const, measure_univ, mul_one])
        · exact (lintegral_mono hσ).trans (by rw [lintegral_const, measure_univ, mul_one])
    _ = _ := by simp only [c₁, mul_pow]; ring

/-- The rate of the flow's moment bound. -/
def flowExp (m' : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((stabRate 2 (mapLip I hI U R) H m' (Idx N n p q) (Fin m)).toNNReal *
    H))

include hB hnull in
/-- **The moment bound of the flow in its parameter**: at each even exponent `2m' + 2`, the mean
power of the running maximum of two solutions' gap is at most a constant times
`|θ − θ'|^{m' + 1}`. -/
theorem flowSol_moment (m' : ℕ) (w : Fin k → Fin N) (θ θ' : Par N n p q k) :
    ∫⁻ ω, (⨆ r ≤ H, ‖flowSol I hI inp H ρ U R hB hnull w θ r ω -
        flowSol I hI inp H ρ U R hB hnull w θ' r ω‖ₑ) ^ ((2 * m' + 2 : ℕ) : ℝ) ∂μ ≤
      flowDataConst (k := k) I hI inp H U R m' * flowExp I hI H U R m' *
        ENNReal.ofReal ‖θ - θ'‖ ^ (m' + 1) := by
  set Z := flowSol I hI inp H ρ U R hB hnull w θ
  set Z' := flowSol I hI inp H ρ U R hB hnull w θ'
  obtain ⟨hc, ha, hZ2, heq⟩ := flowSol_spec I hI inp H ρ U R hB hnull w θ
  obtain ⟨hc', ha', hZ2', heq'⟩ := flowSol_spec I hI inp H ρ U R hB hnull w θ'
  set c := flowCoeff (ℱ := ℱ) I hI inp H ρ U R w θ
  set c' := flowCoeff (ℱ := ℱ) I hI inp H ρ U R w θ'
  set X := hZ2.toLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2)
  set X' := hZ2'.toLp (fun z : ℝ≥0 × Ω ↦ Z' z.1 z.2)
  set refl := PathReflection.floor (mindFloor (C := Fin N) (n := n) (T := Fin p) (Λ := Fin q))
  have hx₀ : StronglyMeasurable[ℱ 0] (flowStart (Ω := Ω) R θ) := stronglyMeasurable_const
  have hx₀' : StronglyMeasurable[ℱ 0] (flowStart (Ω := Ω) R θ') := stronglyMeasurable_const
  have hZp : StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ Z z.1 z.2 :=
    ha.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hc ω).continuousWithinAt
  have hZp' : StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ Z' z.1 z.2 :=
    ha'.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hc' ω).continuousWithinAt
  have hX : X =ᵐ[predMeasure ℱ μ H] fun z ↦ c.solPath B refl (flowStart R θ) X z.1 z.2 :=
    hZ2.coeFn_toLp.trans (ae_predMeasure_of_ae hZp
      (c.stronglyMeasurable_solPath hB refl hnull hx₀ X) heq)
  have hX' : X' =ᵐ[predMeasure ℱ μ H] fun z ↦ c'.solPath B refl (flowStart R θ') X' z.1 z.2 :=
    hZ2'.coeFn_toLp.trans (ae_predMeasure_of_ae hZp'
      (c'.stronglyMeasurable_solPath hB refl hnull hx₀' X') heq')
  have hcongr : ∫⁻ ω, (⨆ r ≤ H, ‖Z r ω - Z' r ω‖ₑ) ^ ((2 * m' + 2 : ℕ) : ℝ) ∂μ =
      ∫⁻ ω, (⨆ r ≤ H, ‖c.solPath B refl (flowStart R θ) X r ω -
        c'.solPath B refl (flowStart R θ') X' r ω‖ₑ) ^ ((2 * m' + 2 : ℕ) : ℝ) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [heq, heq'] with ω h1 h2
    congr 1
    refine iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
    exact congrArg (fun v ↦ ‖v‖ₑ) (congrArg₂ (· - ·) (h1 r) (h2 r))
  have hR₀ : ∀ θ'' : Par N n p q k, ∀ ω, ‖flowStart (Ω := Ω) R θ'' ω‖ₑ ≤ R := fun θ'' ω ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.mp (clampBox_mem R _))
  have hfin := lintegral_iSup_solPath_sub_lt_top (c := c) (c' := c') hB refl hnull
    (K := mapBound I hI U R) (fun z x ↦ locCoeff_drift_le I hI z x)
    (fun z x i j ↦ locCoeff_amp_le I hI z x i j) (fun z x ↦ locCoeff_drift_le I hI z x)
    (fun z x i j ↦ locCoeff_amp_le I hI z x i j) hx₀ (hR₀ θ) (hR₀ θ') X X' m'
  have hgap := locCoeff_gap (ℱ := ℱ) I hI (U := U) (R := R)
    (hpar := measurable_flowPar inp H ρ w θ) (hpar' := measurable_flowPar inp H ρ w θ')
  have hst := stab_bound hB refl hnull hgap (measurable_flowGap I hI inp H ρ U R w θ θ') hx₀ hx₀'
    X X' hX hX' m' hfin
  rw [hcongr]
  refine hst.trans ?_
  have hd := stabData_flow_le (μ := μ) I hI inp H ρ U R m' w θ θ'
  calc stabData refl.lip H m' (Idx N n p q) (Fin m) μ (flowStart R θ) (flowStart R θ')
        (fun z ↦ min (2 * mapBound I hI U R) (mapLip I hI U R *
          ‖flowPar inp H ρ w θ z - flowPar inp H ρ w θ' z‖ₑ))
        (fun z ↦ min (2 * mapBound I hI U R) (mapLip I hI U R *
          ‖flowPar inp H ρ w θ z - flowPar inp H ρ w θ' z‖ₑ)) *
        ENNReal.ofReal (Real.exp ((stabRate refl.lip (mapLip I hI U R) H m'
          (Idx N n p q) (Fin m)).toNNReal * H))
      ≤ (flowDataConst (k := k) I hI inp H U R m' * ENNReal.ofReal ‖θ - θ'‖ ^ (m' + 1)) *
          flowExp I hI H U R m' := mul_le_mul' hd le_rfl
    _ = _ := by ring

end
end MindFormal.A1067NativeFlowKernel
