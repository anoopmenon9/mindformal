import MindFormal.Chapters.Ch06.A753ReadRepairs.NormBrownian
import MindFormal.Tools.A753ReadRepairs.ClockGrid
import MindFormal.Run.A739PassageEvaluation.Native

set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 11.11's deterministic-norm SE4–SE5 on the actual mind: the clock reading started at zero, the
deterministic clock `𝒱` as clock data, the actual comparison as the reflected clock-read driver, and
the dyadic Gaussian integrals with variances `𝒱(z_ℓ) - 𝒱(z_{ℓ-1})`. -/
namespace MindFormal.A753ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open GivenCompleteHistory MindFormal.A699Shared MindFormal.A617Settling
open MindFormal.ReflectedOU (lift lift_zero)
open MindFormal.A739PassageEvaluation
open MindFormal.DeterministicBrownianShift.Joint (continuousSource continuousSource_continuous
  continuousSource_measurable)
open scoped NNReal ENNReal Topology

/-- The clock data of the deterministic norm's clock `𝒱` on `[0, H]`. -/
def normClockData {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ} (hχ : Measurable χ) {C : ℝ}
    (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    (H : ℝ≥0) : ClockData H where
  V := normClock ν χ
  cont := by
    have hint : IntegrableOn (fun w ↦ Real.exp (2 * ν * w) * χ w ^ 2) (uIcc 0 (H : ℝ)) volume := by
      rw [uIcc_of_le H.coe_nonneg]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le H.coe_nonneg).mp
        (clockRate_intervalIntegrable hχ hC le_rfl H.coe_nonneg)
    have h := intervalIntegral.continuousOn_primitive_interval hint
    rwa [uIcc_of_le H.coe_nonneg] at h
  zero := normClock_zero
  κ := (hlow H).choose ^ 2
  κ_pos := pow_pos (hlow H).choose_spec.1 2
  slope a b ha hab hb := normClock_lower hν hχ hC (hlow H).choose_spec.1 ha hab
    (fun s hs ↦ (hlow H).choose_spec.2 s ⟨ha.trans hs.1, hs.2.trans hb⟩)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The clock reading, started at zero on every sample. -/
def clockBM0 (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    (H : ℝ≥0) (j0 : J) : ℝ≥0 → Ω → ℝ :=
  fun v ω ↦ clockBM E a i hν hχ hn hlow H j0 v ω - clockBM E a i hν hχ hn hlow H j0 0 ω

theorem clockBM_zero_ae (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) (H : ℝ≥0) (j0 : J) :
    ∀ᵐ ω ∂μ, clockBM E a i hν hχ hn hlow H j0 0 ω = 0 := by
  filter_upwards [nativeDriver_actIntegral E a i H] with ω hω
  have hs : (extIso hν hχ (detNorm_sq_le E a i hn) hlow H).symm 0 = 0 := by
    rw [OrderIso.symm_apply_eq]
    apply NNReal.coe_injective
    change (0 : ℝ) = (extClock ν χ H 0 : ℝ)
    rw [extClock_zero, NNReal.coe_zero]
  change clockDriver E a i ν H j0 ((extIso hν hχ (detNorm_sq_le E a i hn) hlow H).symm 0) ω = 0
  rw [hs, clockDriver_of_le E a i ν j0 (zero_le : (0 : ℝ≥0) ≤ H)]
  have hc0 : clampH H 0 = ⟨0, le_rfl, H.coe_nonneg⟩ := Subtype.ext (by simp [clampH])
  rw [hc0, lift_zero, hω]
  simp only [Real.toNNReal_zero]
  change progressiveIntegral _ _ _ hB 0 ω = 0
  exact rowCont_zero hB _ _ ω

theorem clockBM_measurable (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) (H : ℝ≥0) (j0 : J) (v : ℝ≥0) :
    Measurable (clockBM E a i hν hχ hn hlow H j0 v) := by
  change Measurable fun ω ↦ clockDriver E a i ν H j0
    ((extIso hν hχ (detNorm_sq_le E a i hn) hlow H).symm v) ω
  unfold clockDriver
  exact (((ContinuousMap.measurable_eval _).comp (MindFormal.A699Shared.lift_measurable
    H.coe_nonneg ν)).comp (nativeDriver_measurable E a _ H)).add
    ((continuousSource_measurable hB j0 _).sub (continuousSource_measurable hB j0 _))

theorem clockBM0_isBrownian (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) (H : ℝ≥0) (j0 : J) :
    IsBrownianReal (clockBM0 E a i hν hχ hn hlow H j0) μ := by
  have hb := clockBM_isBrownian E a i hν hχ hn hlow H j0
  have h0 := clockBM_zero_ae E a i hν hχ hn hlow H j0
  refine ⟨hb.toIsPreBrownianReal.congr fun v ↦ ?_, ae_of_all _ fun ω ↦
    ((clockBM_continuous E a i hν hχ hn hlow H j0 ω).sub continuous_const)⟩
  filter_upwards [h0] with ω hω
  change _ = clockBM E a i hν hχ hn hlow H j0 v ω - clockBM E a i hν hχ hn hlow H j0 0 ω
  rw [hω, sub_zero]

theorem clockBM0_continuous (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) (H : ℝ≥0) (j0 : J) (ω : Ω) :
    Continuous fun v ↦ clockBM0 E a i hν hχ hn hlow H j0 v ω :=
  (clockBM_continuous E a i hν hχ hn hlow H j0 ω).sub continuous_const

theorem clockBM0_zero (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) (H : ℝ≥0) (j0 : J) (ω : Ω) :
    clockBM0 E a i hν hχ hn hlow H j0 0 ω = 0 := sub_self _

theorem clockBM0_measurable (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) (H : ℝ≥0) (j0 : J) (v : ℝ≥0) :
    Measurable (clockBM0 E a i hν hχ hn hlow H j0 v) :=
  (clockBM_measurable E a i hν hχ hn hlow H j0 v).sub
    (clockBM_measurable E a i hν hχ hn hlow H j0 0)

/-- Almost surely, the zero-started clock reading at `𝒱(z)` is the transformed actual driver at
every `z ≤ H`. -/
theorem clockBM0_clock (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) (H : ℝ≥0) (j0 : J) :
    ∀ᵐ ω ∂μ, ∀ z : HorizonTime (H : ℝ),
      clockBM0 E a i hν hχ hn hlow H j0 (normClock ν χ z).toNNReal ω =
        lift H.coe_nonneg ν (nativeDriver E a (.inr (.inl i)) H ω) z := by
  filter_upwards [clockBM_zero_ae E a i hν hχ hn hlow H j0] with ω hω z
  change clockBM E a i hν hχ hn hlow H j0 _ ω - clockBM E a i hν hχ hn hlow H j0 0 ω = _
  rw [hω, sub_zero, clockBM_clock]

/-- A deterministic norm bounded away from zero needs at least one original source. -/
theorem source_nonempty (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hn : DeterministicNorm E a i χ)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) : Nonempty J := by
  obtain ⟨ω, hω⟩ := hn.exists
  obtain ⟨c, hc, hcl⟩ := hlow 0
  have h := hω 0
  have hpos : 0 < χ ((0 : ℝ≥0) : ℝ) ^ 2 := by
    have h0 : 0 < χ 0 := lt_of_lt_of_le hc (hcl 0 ⟨le_rfl, le_rfl⟩)
    simp only [NNReal.coe_zero]
    exact pow_pos h0 2
  rw [← h] at hpos
  by_contra hJ
  rw [not_nonempty_iff] at hJ
  simp at hpos

theorem nativeDriver_zero_ae (a : A) (i : Fin (N a)) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, nativeDriver E a (.inr (.inl i)) H ω ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
  filter_upwards [nativeDriver_actIntegral E a i H] with ω hω
  rw [hω]
  simp only [Real.toNNReal_zero]
  change progressiveIntegral _ _ _ hB 0 ω = 0
  exact rowCont_zero hB _ _ ω

/-- Almost surely the actual comparison is the reflected clock-read driver with its integrating
factor, at every time of the horizon. -/
theorem actual_clock_rep (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    (H : ℝ≥0) (j0 : J) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) {x0 : ℝ}
    (hx0 : 0 ≤ x0) :
    ∀ᵐ ω ∂μ, ∀ z : HorizonTime (H : ℝ), actualComparison E a i H c hc x0 ω z =
      liftedActivity (nativeRate E a) (clockG (nativeRate E a) c hc x0
        (normClockData (nativeRate E a).coe_nonneg hχ (detNorm_sq_le E a i hn) hlow H)
        (clockBM0 E a i (nativeRate E a).coe_nonneg hχ hn hlow H j0)
        (clockBM0_continuous E a i _ hχ hn hlow H j0) ω) z := by
  filter_upwards [clockBM0_clock E a i (nativeRate E a).coe_nonneg hχ hn hlow H j0,
    nativeDriver_zero_ae E a i H] with ω hrep h0 z
  unfold actualComparison
  rw [movingScalar_reflected H.coe_nonneg (nativeRate E a) c hc hx0 _ h0 z]
  have hf : A617Judgment.weightedTarget H.coe_nonneg (nativeRate E a) x0 c hc +
      lift H.coe_nonneg (nativeRate E a) (nativeDriver E a (.inr (.inl i)) H ω) =
      clockG (nativeRate E a) c hc x0
        (normClockData (nativeRate E a).coe_nonneg hχ (detNorm_sq_le E a i hn) hlow H)
        (clockBM0 E a i (nativeRate E a).coe_nonneg hχ hn hlow H j0)
        (clockBM0_continuous E a i _ hχ hn hlow H j0) ω := by
    ext s
    change _ + _ = A617Judgment.weightedTarget H.coe_nonneg (nativeRate E a) x0 c hc s +
      clockBM0 E a i (nativeRate E a).coe_nonneg hχ hn hlow H j0
        (normClock (nativeRate E a) χ s).toNNReal ω
    rw [hrep s]
  rw [hf]
  rfl

/-- SE4 at a deterministic norm on the horizon `H`. -/
theorem actual_SE4 (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    (H : ℝ≥0) (j0 : J) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) {x0 : ℝ}
    (hx0 : 0 ≤ x0) :
    let ν := (E.observed.member a).activity.ν
    let Z := clockBM0 E a i (nativeRate E a).coe_nonneg hχ hn hlow H j0
    ∀ᵐ ω ∂μ, ∀ z : HorizonTime (H : ℝ),
      actualComparison E a i H c hc x0 ω z = Real.exp (-ν * z) *
        ((x0 + targetSupport ν c z + Z (normClock ν χ z).toNNReal ω) -
          min 0 (sInf ((fun w ↦ x0 + targetSupport ν c w +
            Z (normClock ν χ w).toNNReal ω) '' Icc 0 (z : ℝ)))) := by
  intro ν Z
  filter_upwards [actual_clock_rep E a i hχ hn hlow H j0 c hc hx0] with ω hω z
  rw [hω z]
  unfold liftedActivity
  congr 1
  refine floorReflection_sInf H.coe_nonneg _
    (fun w ↦ x0 + targetSupport ν c w + Z (normClock ν χ w).toNNReal ω) (fun s ↦ ?_) z
  change A617Judgment.weightedTarget H.coe_nonneg (nativeRate E a) x0 c hc s +
    Z (normClock (nativeRate E a) χ s).toNNReal ω = _
  rw [A617Judgment.weightedTarget_eq]
  rfl

/-- SE5 at a deterministic norm: the printed dyadic Gaussian integrals with variances
`𝒱(z_ℓ) - 𝒱(z_{ℓ-1})` converge to one minus the passage probability. -/
theorem actual_SE5 (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    {t : ℝ≥0} (ht : 0 < t) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 t)
    (hcn : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ c s) {x0 : ℝ} (hx0 : 0 ≤ x0) {α : ℝ} (hxα : x0 < α) :
    let ν := (E.observed.member a).activity.ν
    Tendsto (fun m ↦ clockGridSurvival ν x0 α (normClock ν χ) c t m) atTop
      (𝓝 (1 - actualPassage E a i t c hc x0 α)) := by
  intro ν
  have := source_nonempty E a i hn hlow
  obtain ⟨j0⟩ := this
  let K := normClockData (nativeRate E a).coe_nonneg hχ (detNorm_sq_le E a i hn) hlow t
  have hν := (nativeRate E a).coe_nonneg
  have hlim := clock_grid_formula ht (nativeRate E a) hc hcn hx0 K
    (clockBM0_isBrownian E a i hν hχ hn hlow t j0) (clockBM0_measurable E a i hν hχ hn hlow t j0)
    (clockBM0_continuous E a i hν hχ hn hlow t j0) (clockBM0_zero E a i hν hχ hn hlow t j0) hxα
  have hP : actualPassage E a i t c hc x0 α = μ.real {ω | ∃ s, α ≤ liftedActivity (nativeRate E a)
      (clockG (nativeRate E a) c hc x0 K (clockBM0 E a i hν hχ hn hlow t j0)
        (clockBM0_continuous E a i hν hχ hn hlow t j0) ω) s} := by
    unfold actualPassage
    apply measureReal_congr
    filter_upwards [actual_clock_rep E a i hχ hn hlow t j0 c hc hx0] with ω hω
    apply propext
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, (hω s) ▸ hs⟩
    · rintro ⟨s, hs⟩; exact ⟨s, (hω s).symm ▸ hs⟩
  rw [hP]
  exact hlim

end
end MindFormal.A753ReadRepairs
