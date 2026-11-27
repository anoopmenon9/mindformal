import MindFormal.Run.A881CalibratedScan.ReadPrice
import MindFormal.Equations.TargetLipschitz
import MindFormal.Run.A699Shared.CalibratedInputTransfer

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881CalibratedScan
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionBounds CompanionAttention
open CalibrationTransfer CountableScopeRepair
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Countable J] in
def completeRaw (a : A) (ω : Ω) (t : ℝ) (j : Fin (N a)) : ℝ :=
  A699Shared.completeRawInput E a t.toNNReal ω j

/-- The calibration enclosure contains primitive entry, complete writer,
input and race inequalities. It supplies neither a target tube nor a native
hit. The original-row battery constructs the noise event. In particular the
full II/III drift bounds below retain signed, uncapped W and v. -/
structure PoolReadCalibration (a : A) (i : Fin (N a)) (H : ℝ≥0) where
  star : MindState (Fin (N a)) (n a) (V a) (Λ a)
  input : Fin (N a) → ℝ
  mode : Fin (N a) → ℝ
  entry : ScanCoord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ
  velocity : ScanCoord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ
  allowance : ScanCoord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ
  loading : ScanCoord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ
  entry_nonnegative : ∀ c, 0 ≤ entry c
  velocity_nonnegative : ∀ c, 0 ≤ velocity c
  allowance_positive : ∀ c, 0 < allowance c
  Lψ : ℝ≥0
  inputs : Set ℝ
  transform : LipschitzOnWith Lψ (E.observed.member a).drift.transform.ψ inputs
  rawLip : Fin (N a) → ℝ
  forcing : Fin (N a) → ℝ
  rawLip_nonnegative : ∀ j, 0 ≤ rawLip j
  forcing_nonnegative : ∀ j, 0 ≤ forcing j
  eY : ℝ
  score_error : 0 ≤ eY
  enclosure : Set Ω
  measurable : MeasurableSet enclosure
  failure : ℝ
  mass : 1 - failure ≤ μ.real enclosure
  rows : ∀ ω ∈ enclosure, ∀ t ∈ Ioc 0 H, ∀ c,
    (∑' j, ‖(E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j‖ₑ ^ 2)
      ≤ ENNReal.ofReal (loading c ^ 2)
  start : ∀ ω ∈ enclosure, ∀ c, |E.observed.path a 0 ω c - star c| ≤ entry c
  writers : ∀ ω ∈ enclosure, ∀ t ∈ Icc (0 : ℝ) H, ∀ c,
    |GivenCompleteHistory.writer E a ω t.toNNReal c| ≤ velocity c
  raw_ranges : ∀ ω ∈ enclosure, ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
    completeRaw E a ω t j ∈ inputs ∧
      rawInput (fun k ↦ (E.observed.member a).drive (input k) (mode k) (mindValue star k))
        (fun k ↦ (E.observed.member a).residue (mindTrace star k))
        (mindRelation star) (mindActivity star) j ∈ inputs
  raw_calibration : ∀ ω ∈ enclosure, ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
    |completeRaw E a ω t j -
      rawInput (fun k ↦ (E.observed.member a).drive (input k) (mode k) (mindValue star k))
        (fun k ↦ (E.observed.member a).residue (mindTrace star k))
        (mindRelation star) (mindActivity star) j| ≤
      rawLip j * ‖E.observed.path a t.toNNReal ω - star‖ + forcing j
  eligible : ∀ ω ∈ enclosure, E.observed.release a ω true = 0
  scores : ∀ ω ∈ enclosure, ∀ t ∈ Icc (0 : ℝ) H, beforeFirst E a H ω t →
    |nativeScore E a ω i t.toNNReal - activityPath E a i ω t| ≤ eY
  rivals : ∀ ω ∈ enclosure, ∀ t ∈ Icc (0 : ℝ) H, beforeFirst E a H ω t →
    ∀ j, j ≠ i → nativeGuard E a ω j t.toNNReal < 0

namespace PoolReadCalibration
variable {E} {a : A} {i : Fin (N a)} {H : ℝ≥0} (C : PoolReadCalibration E a i H)

def nominal : Fin (N a) → ℝ :=
  assembledInputs (E.observed.member a).drift C.input C.mode C.star
def target : ℝ := normalizedTarget (E.observed.member a).activity.σ
  (E.observed.member a).activity.g C.nominal i
def coordinateError (c : ScanCoord (N := N) (n := n) (V := V) (Λ := Λ) a) : ℝ :=
  C.entry c + reflectionFactor ((E.normal.range a).lower c) ((E.normal.range a).upper c) *
    ((H : ℝ) * C.velocity c + C.allowance c)
def motion : ℝ := ‖C.coordinateError‖
def targetError : ℝ := (1 / (E.observed.member a).activity.σ) *
  ∑ j, (C.Lψ : ℝ) * (C.rawLip j * C.motion + C.forcing j)
def activityError : ℝ := C.entry (.inr (.inl i)) + C.targetError + 8 * C.allowance (.inr (.inl i))

omit [Countable J] in
theorem targetError_nonnegative : 0 ≤ C.targetError := by
  apply mul_nonneg (div_nonneg zero_le_one (E.observed.member a).activity.σ_pos.le)
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg C.Lψ.coe_nonneg
    (add_nonneg (mul_nonneg (C.rawLip_nonnegative j) (norm_nonneg _))
      (C.forcing_nonnegative j))

omit [Countable J] in
/-- Every coordinate's entry, complete drift and own innovation is paid
on the same original run. Normal reflection is charged only where present. -/
theorem motion_bound (ω : Ω) (hω : ω ∈ C.enclosure) (G : NativeGeometry E a H ω)
    (hn : ∀ c (t : ℝ≥0), t ≤ H →
      |CompleteProjection.coordinateInnovation E a c t ω| < C.allowance c)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    (∀ c, |E.observed.path a t.toNNReal ω c - C.star c| ≤ C.coordinateError c) ∧
      ‖E.observed.path a t.toNNReal ω - C.star‖ ≤ C.motion := by
  let tH : HorizonTime (H : ℝ) := ⟨t, ht⟩
  have he (c) : |E.observed.path a t.toNNReal ω c - C.star c| ≤ C.coordinateError c := by
    have hd := normal_displacement H.coe_nonneg (G.dynamics c)
      (C.velocity_nonnegative c) (C.allowance_positive c).le tH
      (fun s _ ↦ C.writers ω hω s s.property c) (by
        intro s _
        rw [G.noise_zero, sub_zero, G.noise_actual]
        exact (hn c s.val.toNNReal (Real.toNNReal_le_iff_le_coe.mpr s.property.2)).le)
    simp only [nativeCoordinate, ContinuousMap.coe_mk, tH, Real.toNNReal_zero] at hd
    have hF := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ht.2 (C.velocity_nonnegative c))
      (reflectionFactor_nonneg ((E.normal.range a).lower c) ((E.normal.range a).upper c))
    have he0 := C.start ω hω c
    have hh := abs_sub_le (E.observed.path a t.toNNReal ω c) (E.observed.path a 0 ω c) (C.star c)
    dsimp only [coordinateError]
    linarith
  refine ⟨he, ?_⟩
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg C.coordinateError)).mpr
  intro c
  exact (he c).trans ((le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm C.coordinateError c))

omit [Countable J] in
theorem target_bound (ω : Ω) (hω : ω ∈ C.enclosure) (G : NativeGeometry E a H ω)
    (hn : ∀ c (t : ℝ≥0), t ≤ H →
      |CompleteProjection.coordinateInnovation E a c t ω| < C.allowance c)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    |targetPath E a i ω t - C.target| ≤ C.targetError := by
  have hs := (C.motion_bound ω hω G hn t ht).2
  apply (normalizedTarget_lipschitz (g := (E.observed.member a).activity.g)
    (E.observed.member a).activity.σ_pos
    (GivenCompleteHistory.support E.observed a t.toNNReal ω) C.nominal
    (fun _ ↦ (E.observed.member a).transform.nonneg _)
    (fun _ ↦ (E.observed.member a).transform.nonneg _) i).trans
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg zero_le_one (E.observed.member a).activity.σ_pos.le)
  apply Finset.sum_le_sum
  intro j _
  have hψ := C.transform.dist_le_mul _ (C.raw_ranges ω hω t ht j).1
    _ (C.raw_ranges ω hω t ht j).2
  rw [Real.dist_eq, Real.dist_eq] at hψ
  exact hψ.trans (mul_le_mul_of_nonneg_left
    ((C.raw_calibration ω hω t ht j).trans
      (add_le_add (mul_le_mul_of_nonneg_left hs (C.rawLip_nonnegative j)) le_rfl))
    C.Lψ.coe_nonneg)

omit [Countable J] in
/-- The calibrated R17/R18 support is the same complete denominator,
including the target's own support and every other contributor. -/
theorem target_representation (σ z d sizes : ℝ)
    (hz : C.nominal i = z)
    (hother : (E.observed.member a).activity.σ + ∑ j ∈ Finset.univ.erase i, C.nominal j =
      σ + (sizes - 1) * d) :
    C.target = scanTarget σ z d (E.observed.member a).activity.g sizes := by
  classical
  have hp : pool (E.observed.member a).activity.σ C.nominal = scanPool σ z d sizes := by
    unfold pool
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hz]
    dsimp [scanPool]
    linarith
  simp only [target, normalizedTarget, hp, hz, scanTarget]

/-- Full native read, with all original activity/relation/value loading
prices and the calibrated full-pool error derived above. This does not
assert an overt V report. -/
theorem native_read
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.enclosure ∧
      1 - min 1 (C.failure + readBill a H C.allowance C.loading) ≤ μ.real good ∧
      ∀ ω ∈ good,
        (∀ c (t : ℝ≥0), t ≤ H →
          |CompleteProjection.coordinateInnovation E a c t ω| < C.allowance c) ∧
        AwarenessRead E a i H C.target (mindActivity C.star i) C.activityError ω ∧
        FocusRead E a i H C.target (mindActivity C.star i) (C.activityError + C.eY) ω := by
  apply native_read_price E a i H hlo hup C.target (mindActivity C.star i)
    (C.entry (.inr (.inl i))) C.targetError C.eY C.allowance C.loading
    C.allowance_positive C.enclosure C.measurable C.failure C.mass C.rows
  intro ω hω G hn
  exact ⟨C.entry_nonnegative _, C.targetError_nonnegative, C.score_error,
    by simpa only [activityPath, GivenCompleteHistory.activity, mindActivity,
      Real.toNNReal_zero] using C.start ω hω (.inr (.inl i)),
    C.eligible ω hω, C.target_bound ω hω G hn,
    C.scores ω hω, C.rivals ω hω⟩

end PoolReadCalibration
end
end MindFormal.A881CalibratedScan
