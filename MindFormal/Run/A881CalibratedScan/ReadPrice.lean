import MindFormal.Run.A881CalibratedScan.Popout
import MindFormal.Run.A881NativeBudgets.NoiseBudget
import MindFormal.Equations.A881CalibratedScan.FirstRead
import MindFormal.Run.CalibrationTransfer.Coordinates

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881CalibratedScan
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionBounds CompanionAttention
open CountableScopeRepair A699Shared
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

abbrev ScanCoord (a : A) :=
  CountableContinuationRepair.Coord (N := N) (n := n) (V := V) (Λ := Λ) a

def readBill (a : A) (H : ℝ≥0) (b G : ScanCoord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ) : ℝ :=
  ∑ c, rowPrice (b c) (G c ^ 2 * (H : ℝ))

omit [Countable J] in
def nativeReadPath (a : A) (i : Fin (N a)) (H : ℝ≥0) (ω : Ω) :
    C(HorizonTime (H : ℝ), ℝ) :=
  ⟨fun t ↦ activityPath E a i ω t,
    (((GivenCompleteHistory.activity_continuous E.observed a ω i).comp
      continuous_real_toNNReal).comp continuous_subtype_val)⟩

/-- Calibration refers to the *complete actual* target throughout the read.
It includes self-load, old traces, native pulses, and all signed II/III
movement. Noise is deliberately absent: the original-row battery supplies it.
The preparation/enclosure failure is charged once. -/
structure ReadPreparation (a : A) (i : Fin (N a)) (H : ℝ≥0) (ω : Ω)
    (K z e₀ dT eY : ℝ) : Prop where
  entry_error : 0 ≤ e₀
  target_error : 0 ≤ dT
  score_error : 0 ≤ eY
  entry : |activityPath E a i ω 0 - z| ≤ e₀
  eligible : E.observed.release a ω true = 0
  targets : ∀ t ∈ Icc (0 : ℝ) H, |targetPath E a i ω t - K| ≤ dT
  scores : ∀ t ∈ Icc (0 : ℝ) H, beforeFirst E a H ω t →
    |nativeScore E a ω i t.toNNReal - activityPath E a i ω t| ≤ eY
  rivals : ∀ t ∈ Icc (0 : ℝ) H, beforeFirst E a H ω t → ∀ j, j ≠ i →
    nativeGuard E a ω j t.toNNReal < 0

def FocusRead (a : A) (i : Fin (N a)) (H : ℝ≥0) (K z err : ℝ) (ω : Ω) : Prop :=
  let b := max (E.observed.member a).reads.awarenessBar (E.observed.member a).reads.attentionBar
  z < b - err → b + err < K →
    referenceLatency (E.observed.member a).activity.ν K z (b + err) ≤ H →
    ∃ t ∈ Icc (referenceLatency (E.observed.member a).activity.ν K z (b - err))
      (referenceLatency (E.observed.member a).activity.ν K z (b + err)),
      ((nativeClock E a H ω true).search 0).event = some (t, i)

def AwarenessRead (a : A) (i : Fin (N a)) (H : ℝ≥0) (K z err : ℝ) (ω : Ω) : Prop :=
  let b := (E.observed.member a).reads.awarenessBar
  z < b - err → b + err < K →
    referenceLatency (E.observed.member a).activity.ν K z (b + err) ≤ H →
    ∃ t : HorizonTime (H : ℝ),
      (t : ℝ) ∈ Icc (referenceLatency (E.observed.member a).activity.ν K z (b - err))
        (referenceLatency (E.observed.member a).activity.ν K z (b + err)) ∧
      b ≤ activityPath E a i ω t ∧
      (∀ s : HorizonTime (H : ℝ), s < t → activityPath E a i ω s < b) ∧
      compactFirstHit H.coe_nonneg b (nativeReadPath E a i H ω) = (t.val.toNNReal : ℝ≥0∞)

/-- One paid all-original-coordinate event supports both raw first awareness
and first native focus. No independence, reset or conditional-success kernel
is used. Link/value noise is paid even when Y=x ignores values. -/
theorem native_read_price (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (K z e₀ dT eY : ℝ)
    (b G : ScanCoord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ)
    (hb : ∀ c, 0 < b c)
    (P : Set Ω) (hm : MeasurableSet P) (εP : ℝ) (hp : 1 - εP ≤ μ.real P)
    (hrow : ∀ ω ∈ P, ∀ t ∈ Ioc 0 H, ∀ c,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (G c ^ 2))
    (hprep : ∀ ω ∈ P, CalibrationTransfer.NativeGeometry E a H ω →
      (∀ c (t : ℝ≥0), t ≤ H → |CompleteProjection.coordinateInnovation E a c t ω| < b c) →
      ReadPreparation E a i H ω K z e₀ dT eY) :
    let err := e₀ + dT + 8 * b (.inr (.inl i))
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ P ∧
      1 - min 1 (εP + readBill a H b G) ≤ μ.real good ∧
      ∀ ω ∈ good,
        (∀ c (t : ℝ≥0), t ≤ H → |CompleteProjection.coordinateInnovation E a c t ω| < b c) ∧
        AwarenessRead E a i H K z err ω ∧ FocusRead E a i H K z (err + eY) ω := by
  have hQ := ((native_held_prefix_error E a i H hlo hup).and
    (native_calibrated_focus E a i H hlo hup)).and
      (CalibrationTransfer.native_geometry E a H)
  obtain ⟨good, hgm, hsub, hmass, hg⟩ :=
    A881NativeBudgets.native_noise_budget E a H b G hb P hm hp hrow hQ
  refine ⟨good, hgm, hsub, hmass, ?_⟩
  intro ω hω
  have C := hprep ω (hsub hω) (Classical.choice (hg ω hω).1.2) (hg ω hω).2
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      |innovationPath E a i ω t| ≤ b (.inr (.inl i)) :=
    ((hg ω hω).2 _ t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)).le
  have he : 0 ≤ e₀ + dT + 8 * b (.inr (.inl i)) := by
    linarith [C.entry_error, C.target_error, hb (.inr (.inl i))]
  refine ⟨(hg ω hω).2, ?_, ?_⟩
  · intro hz ha hH
    apply first_read_bracket H (nativeReadPath E a i H ω)
      (E.observed.member a).activity.ν_pos he hz ha hH
    intro t
    exact (hg ω hω).1.1.1 K z e₀ dT (b (.inr (.inl i))) C.entry_error C.target_error
      (hb _).le C.entry t t.property
      (fun u hu ↦ C.targets u ⟨hu.1,hu.2.trans t.property.2⟩)
      (fun u hu ↦ hn u ⟨hu.1,hu.2.trans t.property.2⟩)
  · apply (hg ω hω).1.1.2 K z e₀ dT (b (.inr (.inl i))) eY
    exact ⟨C.entry_error,C.target_error,(hb _).le,C.score_error,C.entry,C.eligible,
      fun t ht _ ↦ C.targets t ht, fun t ht _ ↦ hn t ht,C.scores,C.rivals⟩

end
end MindFormal.A881CalibratedScan
