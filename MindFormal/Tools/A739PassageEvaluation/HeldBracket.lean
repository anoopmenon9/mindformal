import MindFormal.Tools.A739PassageEvaluation.LinearBoundary
import MindFormal.Tools.A699Shared.LiftMeasurable
import MindFormal.Tools.A699Shared.ReferenceRace
import MindFormal.Tools.ReflectedOU.ProcessLaw
import MindFormal.Tools.ReflectedOU.TimeChange
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G10, SW14: the constant-target passage bracket. The integrating factor turns
the free comparison into a Brownian motion on the clock `υ = (e^{2νt}-1)/(2ν)`
against the concave boundary `[(α-T)√(1+2νυ) + T - x⁰]/χ`, which lies between its
chord and its tangent; the floor costs at most the Brownian probability of
reaching `-x⁰/χ`. -/

namespace MindFormal.A739PassageEvaluation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open MindFormal.A695LearningValue (upperNormal)
open MindFormal.DeterministicBrownianShift MindFormal.DeterministicBrownianShift.Joint
open MindFormal.A699Shared MindFormal.ReflectedOU
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

/-- The reflected scalar comparison on a one-source ground: rate `ν`, deterministic
target curve `c`, start `x0`, driven by `χ W` with `W` the source, on `[0, H]`. -/
def sourceComparison (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (x0 χ : ℝ) (ω : Ω) : C(HorizonTime (H : ℝ), ℝ) :=
  movingScalar H.coe_nonneg ν c hc x0 (loadedCompactPath χ H (sourcePaths hB H ω ()))

/-- Its closed passage probability of level `α` by the horizon. -/
def sourcePassage (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (x0 χ α : ℝ) : ℝ :=
  μ.real {ω | ∃ t, α ≤ sourceComparison hB H ν c hc x0 χ ω t}

omit mΩ in
theorem integralProcess_loading (ν G : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    integralProcess ν G W t ω = G * integralProcess ν 1 W t ω := by
  unfold integralProcess
  have he : (∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν * s) * (G * (W s.toNNReal ω - W 0 ω))) =
      G * ∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν * s) * (1 * (W s.toNNReal ω - W 0 ω)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    ring
  rw [he]
  ring

omit [IsProbabilityMeasure μ] in
/-- The comparison is the explicit reflected integrating-factor formula of its
driver, on every sample. -/
theorem sourceComparison_formula (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) {x0 : ℝ} (hx0 : 0 ≤ x0) (χ : ℝ) (ω : Ω)
    (t : HorizonTime (H : ℝ)) :
    sourceComparison hB H ν c hc x0 χ ω t = Real.exp (-(ν : ℝ) * t) *
      floorReflection (A617Judgment.weightedTarget H.coe_nonneg ν x0 c hc +
        lift H.coe_nonneg ν (loadedCompactPath χ H (sourcePaths hB H ω ()))) t :=
  movingScalar_reflected H.coe_nonneg ν c hc hx0 _ (loadedCompactPath_zero χ H _) t

omit [IsProbabilityMeasure μ] in
theorem lift_source (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0) (χ : ℝ) (ω : Ω)
    (s : HorizonTime (H : ℝ)) :
    lift H.coe_nonneg ν (loadedCompactPath χ H (sourcePaths hB H ω ())) s =
      χ * integralProcess ν 1 (continuousSource hB ()) ⟨s, s.2.1⟩ ω := by
  rw [loadedCompactPath_source, lift_loadedPath, integralProcess_loading]

theorem integral_exp_const (ν T : ℝ) (hν : 0 < ν) (t : ℝ) :
    ν * ∫ s in (0 : ℝ)..t, Real.exp (ν * s) * T = T * (Real.exp (ν * t) - 1) := by
  have hd (x : ℝ) : HasDerivAt (fun s ↦ T * Real.exp (ν * s) / ν)
      (Real.exp (ν * x) * T) x := by
    have h := (((hasDerivAt_id x).const_mul ν).exp.const_mul T).div_const ν
    simp only [id, mul_one] at h
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun s ↦ Real.exp (ν * s) * T).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  field_simp

omit [IsProbabilityMeasure μ] in
/-- The source as a Brownian motion with its own natural filtration. -/
theorem continuousSource_ground (hB : BrownianFiltration μ ℱ B) :
    BrownianFiltration μ (Filtration.natural (continuousSource hB ())
      (fun t ↦ (continuousSource_measurable hB () t).stronglyMeasurable))
      (fun _ : Unit ↦ continuousSource hB ()) :=
  BrownianFiltration.singleton_natural (hB.brownian ()).toIsPreBrownianReal.isBrownianReal_mk
    (continuousSource_measurable hB ())

/-- The integrating-factor driver on its exponential clock, a Brownian motion. -/
def sourceClock (hB : BrownianFiltration μ ℱ B) {ν : ℝ} (hν : 0 < ν) {G : ℝ} (hG : 0 < G) :
    ℝ≥0 → Ω → ℝ :=
  clockBrownian hν hG (continuousSource hB ())

theorem sourceClock_isBrownian (hB : BrownianFiltration μ ℱ B) {ν : ℝ} (hν : 0 < ν)
    {G : ℝ} (hG : 0 < G) : IsBrownianReal (sourceClock hB hν hG) μ :=
  clockBrownian_isBrownian (continuousSource_ground hB) hν hG

omit [IsProbabilityMeasure μ] in
theorem sourceClock_continuous (hB : BrownianFiltration μ ℱ B) {ν : ℝ} (hν : 0 < ν)
    {G : ℝ} (hG : 0 < G) (ω : Ω) : Continuous fun s ↦ sourceClock hB hν hG s ω :=
  clockBrownian_continuous hν hG (continuousSource_continuous hB () ω)

/-- SW14, the constant-target passage bracket, for the reflected comparison with
held target `T`, rate `ν > 0`, constant positive loading `χ`, start `x0`, need
`α`, horizon `H > 0`, with `0 ≤ T < α` and `0 ≤ x0 < α`: with
`υ_H = (e^{2νH}-1)/(2ν)`, `ℓ₀ = (α-x0)/χ`, `ℓ_tan = ν(α-T)/χ`,
`ℓ_sec = (α-T)(e^{νH}-1)/(χ υ_H)` and `ε_floor = min{1, 2N̄(x0/(χ√υ_H))}`,
the hit probability `P_H` obeys `𝓗(ℓ₀,ℓ_tan,υ_H) ≤ P_H ≤ min{1, 𝓗(ℓ₀,ℓ_sec,υ_H) + ε_floor}`. -/
theorem held_bracket (hB : BrownianFiltration μ ℱ B) {ν : ℝ≥0} (hν : 0 < ν) {χ : ℝ}
    (hχ : 0 < χ) {H : ℝ≥0} (hH : 0 < H) {T x0 α : ℝ} (hT : 0 ≤ T) (hTα : T < α)
    (hx0 : 0 ≤ x0) (hxα : x0 < α) :
    let υH := (Real.exp (2 * ν * H) - 1) / (2 * ν)
    let ℓ0 := (α - x0) / χ
    let P := sourcePassage hB H ν (fun _ ↦ T) intervalIntegrable_const x0 χ α
    lineCross ℓ0 (ν * (α - T) / χ) υH ≤ P ∧
      P ≤ min 1 (lineCross ℓ0 ((α - T) * (Real.exp (ν * H) - 1) / (χ * υH)) υH +
        min 1 (2 * upperNormal (x0 / (χ * Real.sqrt υH)))) := by
  intro υH ℓ0 P
  have hν' : (0 : ℝ) < ν := hν
  let Z := sourceClock hB hν' one_pos
  have hZ : IsBrownianReal Z μ := sourceClock_isBrownian hB hν' one_pos
  let υ : ℝ≥0 → ℝ≥0 := clockNN hν' 1
  have hυ (t : ℝ≥0) : (υ t : ℝ) = (Real.exp (2 * ν * t) - 1) / (2 * ν) := by
    change clock ν 1 t = _
    simp [clock]
  have hυH : (υ H : ℝ) = υH := hυ H
  have hυHpos : 0 < υH := by
    simp only [υH]
    apply div_pos _ (by positivity)
    have := Real.one_lt_exp_iff.mpr (show 0 < 2 * (ν : ℝ) * H by positivity)
    linarith
  have hυH0 : υ H ≠ 0 := by
    intro h
    have := hυH
    rw [h, NNReal.coe_zero] at this
    linarith
  -- the free path in clock coordinates
  let F : Ω → HorizonTime (H : ℝ) → ℝ := fun ω t ↦
    x0 + T * (Real.exp (ν * t) - 1) + χ * Z (υ ⟨t, t.2.1⟩) ω
  have hform (ω : Ω) (t : HorizonTime (H : ℝ)) :
      sourceComparison hB H ν (fun _ ↦ T) intervalIntegrable_const x0 χ ω t =
        Real.exp (-(ν : ℝ) * t) * (F ω t + floorRegulator
          (A617Judgment.weightedTarget H.coe_nonneg ν x0 (fun _ ↦ T) intervalIntegrable_const +
            lift H.coe_nonneg ν (loadedCompactPath χ H (sourcePaths hB H ω ()))) t) := by
    rw [sourceComparison_formula hB H ν _ _ hx0 χ ω t]
    congr 1
    change (A617Judgment.weightedTarget H.coe_nonneg ν x0 (fun _ ↦ T) intervalIntegrable_const +
        lift H.coe_nonneg ν (loadedCompactPath χ H (sourcePaths hB H ω ()))) t + _ = _
    congr 1
    rw [ContinuousMap.add_apply, A617Judgment.weightedTarget_eq, lift_source,
      integral_exp_const (ν : ℝ) T hν' t, integralProcess_clock hν' one_pos]
    rfl
  have hfree_eq (ω : Ω) (t : HorizonTime (H : ℝ)) :
      (A617Judgment.weightedTarget H.coe_nonneg ν x0 (fun _ ↦ T) intervalIntegrable_const +
        lift H.coe_nonneg ν (loadedCompactPath χ H (sourcePaths hB H ω ()))) t = F ω t := by
    rw [ContinuousMap.add_apply, A617Judgment.weightedTarget_eq, lift_source,
      integral_exp_const (ν : ℝ) T hν' t, integralProcess_clock hν' one_pos]
    rfl
  -- the events
  let Pset := {ω | ∃ t, α ≤ sourceComparison hB H ν (fun _ ↦ T) intervalIntegrable_const x0 χ ω t}
  let Free := {ω | ∃ t : HorizonTime (H : ℝ), α ≤ Real.exp (-(ν : ℝ) * t) * F ω t}
  let ℓtan := ν * (α - T) / χ
  let ℓsec := (α - T) * (Real.exp (ν * H) - 1) / (χ * υH)
  let Tan := {ω | ∃ u ≤ υ H, ℓ0 + ℓtan * u ≤ Z u ω}
  let Sec := {ω | ∃ u ≤ υ H, ℓ0 + ℓsec * u ≤ Z u ω}
  let Flo := {ω | ∃ u ≤ υ H, x0 / χ ≤ (-Z) u ω}
  -- the free hit at time t is the clock-coordinate inequality
  have hfree_iff (ω : Ω) (t : HorizonTime (H : ℝ)) :
      α ≤ Real.exp (-(ν : ℝ) * t) * F ω t ↔
        (α - T) * Real.exp (ν * t) + T - x0 ≤ χ * Z (υ ⟨t, t.2.1⟩) ω := by
    have hE := Real.exp_pos ((ν : ℝ) * t)
    rw [show Real.exp (-(ν : ℝ) * t) = (Real.exp (ν * t))⁻¹ by rw [← Real.exp_neg]; ring_nf,
      ← div_eq_inv_mul, le_div_iff₀ hE]
    simp only [F]
    constructor <;> intro h <;> nlinarith
  have hTanFree : Tan ⊆ Free := by
    rintro ω ⟨u, hu, hh⟩
    let t := inverseClock hν' one_pos u
    have hut : υ t = u := clock_inverse hν' one_pos u
    have htH : t ≤ H := by
      apply (clockNN_strictMono hν' one_pos).le_iff_le.mp
      change υ t ≤ υ H
      rw [hut]
      exact hu
    refine ⟨⟨t, t.coe_nonneg, by exact_mod_cast htH⟩, (hfree_iff ω _).mpr ?_⟩
    have hZe : Z (υ ⟨(t : ℝ), t.coe_nonneg⟩) ω = Z u ω := by
      rw [show (⟨(t : ℝ), t.coe_nonneg⟩ : ℝ≥0) = t from rfl, hut]
    rw [hZe]
    have hut' : (u : ℝ) = (Real.exp (2 * ν * t) - 1) / (2 * ν) := by rw [← hut, hυ]
    set E := Real.exp (ν * (t : ℝ))
    have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hν'.le t.coe_nonneg)
    have hE2 : Real.exp (2 * ν * t) = E ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hE2] at hut'
    have hh' : ℓ0 + ℓtan * u ≤ Z u ω := hh
    simp only [ℓ0, ℓtan] at hh'
    have hk : χ * (ℓ0 + ℓtan * u) = (α - x0) + ν * (α - T) * u := by
      simp only [ℓ0, ℓtan]; field_simp
    have hu2 : ν * (α - T) * u = (α - T) * (E ^ 2 - 1) / 2 := by
      rw [hut']; field_simp
    have h1 : χ * (ℓ0 + ℓtan * u) ≤ χ * Z u ω := mul_le_mul_of_nonneg_left hh hχ.le
    nlinarith [sq_nonneg (E - 1)]
  have hFreeP : Free ⊆ Pset := by
    rintro ω ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hform]
    have hreg := floorRegulator_ge (A617Judgment.weightedTarget H.coe_nonneg ν x0 (fun _ ↦ T)
      intervalIntegrable_const + lift H.coe_nonneg ν
        (loadedCompactPath χ H (sourcePaths hB H ω ()))) t t le_rfl
    have hr : 0 ≤ floorRegulator (A617Judgment.weightedTarget H.coe_nonneg ν x0 (fun _ ↦ T)
      intervalIntegrable_const + lift H.coe_nonneg ν
        (loadedCompactPath χ H (sourcePaths hB H ω ()))) t := (le_max_right _ _).trans hreg
    nlinarith [Real.exp_pos (-(ν : ℝ) * t)]
  have hPFF : Pset ⊆ Free ∪ Flo := by
    rintro ω ⟨t, ht⟩
    by_cases hpos : ∀ s : HorizonTime (H : ℝ), 0 ≤ F ω s
    · left
      refine ⟨t, ?_⟩
      have hr : floorRegulator (A617Judgment.weightedTarget H.coe_nonneg ν x0 (fun _ ↦ T)
          intervalIntegrable_const + lift H.coe_nonneg ν
            (loadedCompactPath χ H (sourcePaths hB H ω ()))) t ≤ 0 :=
        floorRegulator_le _ t le_rfl fun s _ ↦ by rw [hfree_eq]; linarith [hpos s]
      rw [hform] at ht
      nlinarith [Real.exp_pos (-(ν : ℝ) * t)]
    · right
      push Not at hpos
      obtain ⟨s, hs⟩ := hpos
      refine ⟨υ ⟨s, s.2.1⟩, (clockNN_strictMono hν' one_pos).monotone
        (show (⟨s, s.2.1⟩ : ℝ≥0) ≤ H from s.2.2), ?_⟩
      have hT1 : 0 ≤ T * (Real.exp (ν * s) - 1) :=
        mul_nonneg hT (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hν'.le s.2.1)))
      simp only [F] at hs
      change x0 / χ ≤ -(Z (υ ⟨s, s.2.1⟩) ω)
      rw [div_le_iff₀ hχ]
      nlinarith
  have hFreeSec : Free ⊆ Sec := by
    rintro ω ⟨t, ht⟩
    have hh := (hfree_iff ω t).mp ht
    refine ⟨υ ⟨t, t.2.1⟩, (clockNN_strictMono hν' one_pos).monotone
      (show (⟨t, t.2.1⟩ : ℝ≥0) ≤ H from t.2.2), ?_⟩
    have hut : (υ ⟨t, t.2.1⟩ : ℝ) = (Real.exp (2 * ν * t) - 1) / (2 * ν) := hυ _
    set E := Real.exp (ν * (t : ℝ))
    set S := Real.exp (ν * (H : ℝ))
    have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hν'.le t.2.1)
    have hES : E ≤ S := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hν'.le)
    have hS1 : 1 < S := Real.one_lt_exp_iff.mpr (mul_pos hν' hH)
    have hE2 : Real.exp (2 * ν * t) = E ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    have hS2 : Real.exp (2 * ν * H) = S ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [hE2] at hut
    have hυHe : υH = (S ^ 2 - 1) / (2 * ν) := by
      change (Real.exp (2 * ν * H) - 1) / (2 * ν) = _
      rw [hS2]
    -- the chord lies below the boundary on the clock interval
    have hkey : χ * (ℓ0 + ℓsec * (υ ⟨t, t.2.1⟩ : ℝ)) =
        (α - x0) + (α - T) * (S - 1) * (E ^ 2 - 1) / (S ^ 2 - 1) := by
      have hSdef : Real.exp (ν * H) = S := rfl
      simp only [ℓ0, ℓsec]
      rw [hut, hυHe, hSdef]
      have hS0 : S ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp
    have hchord : (α - x0) + (α - T) * (S - 1) * (E ^ 2 - 1) / (S ^ 2 - 1) ≤
        (α - T) * E + T - x0 := by
      have hS0 : 0 < S ^ 2 - 1 := by nlinarith
      have hαT : 0 < α - T := by linarith
      have hfrac : (α - T) * (S - 1) * (E ^ 2 - 1) / (S ^ 2 - 1) ≤ (α - T) * (E - 1) := by
        rw [div_le_iff₀ hS0]
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hαT.le (sub_nonneg.mpr hE1))
          (sub_nonneg.mpr hS1.le)) (sub_nonneg.mpr hES)]
      linarith
    have := hkey.symm ▸ hchord
    have h2 : χ * (ℓ0 + ℓsec * (υ ⟨t, t.2.1⟩ : ℝ)) ≤ χ * Z (υ ⟨t, t.2.1⟩) ω := by linarith
    exact le_of_mul_le_mul_left h2 hχ
  -- probabilities
  have hℓ0 : 0 ≤ ℓ0 := div_nonneg (by linarith) hχ.le
  have hPTan : μ.real Tan = lineCross ℓ0 ℓtan υH := by
    rw [← hυH]; exact line_cross hZ hℓ0 ℓtan hυH0
  have hPSec : μ.real Sec = lineCross ℓ0 ℓsec υH := by
    rw [← hυH]; exact line_cross hZ hℓ0 ℓsec hυH0
  have hPFlo : μ.real Flo = 2 * upperNormal (x0 / (χ * Real.sqrt υH)) := by
    have h := BrownianFiltration.reflection_principle hZ.neg (div_nonneg hx0 hχ.le) hυH0
    rw [h, gaussian_tail_upperNormal hυH0, hυH, div_div]
  have hP : P = μ.real Pset := rfl
  refine ⟨?_, ?_⟩
  · rw [← hPTan, hP]
    exact measureReal_mono (hTanFree.trans hFreeP)
  · have h1 : μ.real Pset ≤ μ.real Sec + μ.real Flo :=
      (measureReal_mono (hPFF.trans (union_subset_union_left _ hFreeSec))).trans
        (measureReal_union_le _ _)
    have h2 : μ.real Pset ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ μ.real Sec := measureReal_nonneg
    rw [hPSec, hPFlo] at h1
    rw [hPSec] at h3
    rw [hP]
    refine le_min h2 ?_
    rcases le_total (2 * upperNormal (x0 / (χ * Real.sqrt υH))) 1 with hle | hle
    · rw [min_eq_right hle]; exact h1
    · rw [min_eq_left hle]; linarith

end
end MindFormal.A739PassageEvaluation
