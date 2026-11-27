import MindFormal.Run.A909EvocationLaws.ActTimes
import MindFormal.Tools.A909EvocationLaws.WindowShift
import MindFormal.Run.CountableContinuationRepair.Margins
import MindFormal.Run.A897NativeProbability.ConditionalWindows
import MindFormal.Tools.A881NativeLaw.StoppedMean
set_option linter.style.header false
set_option linter.style.longLine false

/-! A conditional native-act certificate at the `k`-th choice. From the
history at the preceding act, a verified noiseless full-writer reference over
a window, local writer and row bounds on a state box around the carried state,
and reference read margins certify the next act. The conditional innovation
price and the corridor are derived; no act, event or probability is supplied. -/

namespace MindFormal.A909EvocationLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair A897NativeProbability A881NativeLaw
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)

/-- The carried start time of the `k`-th choice, on the event that it is reached. -/
def startAt (k : ℕ) (ω : Ω) : ℝ≥0 := WithTop.untopD 0 (trialStart E.observed a k ω)

/-- The actual state's increment since the start of the `k`-th choice. -/
def carriedIncrement (k : ℕ) (t : ℝ≥0) (ω : Ω) : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ :=
  E.observed.path a t ω -
    stoppedProcess (fun t ω ↦ E.observed.path a t ω) (trialStart E.observed a k) t ω

omit [Fintype J] in
theorem untopA_coe_nnreal (r : ℝ≥0) : ((r : WithTop ℝ≥0)).untopA = r := rfl

omit [Fintype J] in
theorem carriedIncrement_adapted (k : ℕ) : StronglyAdapted ℱ (carriedIncrement E a k) := by
  have hp := ((E.observed.adapted a).isStronglyProgressive_of_continuous
    (E.observed.continuous a)).stronglyAdapted_stoppedProcess
      (trialStart_stopping E.observed a k)
  exact (E.observed.adapted a).sub hp

omit [Fintype J] in
theorem stopped_continuous (k : ℕ) (ω : Ω) :
    Continuous fun t ↦ stoppedProcess (fun t ω ↦ E.observed.path a t ω)
      (trialStart E.observed a k) t ω := by
  unfold stoppedProcess
  cases h : trialStart E.observed a k ω with
  | top =>
    have he : (fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) ⊤).untopA) = fun t ↦ t := by
      funext t
      rw [min_eq_left le_top, untopA_coe_nnreal]
    exact (E.observed.continuous a ω).comp (show Continuous (fun t : ℝ≥0 ↦
      (min (t : WithTop ℝ≥0) ⊤).untopA) from by rw [he]; exact continuous_id)
  | coe τ =>
    have he : (fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) (τ : WithTop ℝ≥0)).untopA) =
        fun t ↦ min t τ := by
      funext t
      rw [← WithTop.coe_min, untopA_coe_nnreal]
    exact (E.observed.continuous a ω).comp (show Continuous (fun t : ℝ≥0 ↦
      (min (t : WithTop ℝ≥0) (τ : WithTop ℝ≥0)).untopA) from by
        rw [he]; exact continuous_id.min continuous_const)

omit [Fintype J] in
theorem carriedIncrement_continuous (k : ℕ) (ω : Ω) :
    Continuous fun t ↦ carriedIncrement E a k t ω :=
  (E.observed.continuous a ω).sub (stopped_continuous E a k ω)

/-- The first time the carried increment reaches the box size. -/
def boxExit (k : ℕ) (ρ : ℝ≥0) : Ω → WithTop ℝ≥0 := exitTime (carriedIncrement E a k) ρ

omit [Fintype J] in
theorem boxExit_stopping (k : ℕ) (ρ : ℝ≥0) : IsStoppingTime ℱ (boxExit E a k ρ) :=
  isStoppingTime_exitTime (carriedIncrement_adapted E a k) (carriedIncrement_continuous E a k) ρ

omit [Fintype J] in
theorem trialStart_eq {k : ℕ} {ω : Ω} (h : trialStart E.observed a k ω < ⊤) :
    trialStart E.observed a k ω = (startAt E a k ω : WithTop ℝ≥0) := by
  unfold startAt
  cases hk : trialStart E.observed a k ω with
  | top => rw [hk] at h; exact absurd h (lt_irrefl _)
  | coe τ => rfl

omit [Fintype J] in
theorem carriedIncrement_before {k : ℕ} {ω : Ω} (h : trialStart E.observed a k ω < ⊤)
    {t : ℝ≥0} (ht : t ≤ startAt E a k ω) : carriedIncrement E a k t ω = 0 := by
  unfold carriedIncrement stoppedProcess
  rw [trialStart_eq E a h, ← WithTop.coe_min, untopA_coe_nnreal, min_eq_left ht, sub_self]

omit [Fintype J] in
theorem carriedIncrement_after {k : ℕ} {ω : Ω} (h : trialStart E.observed a k ω < ⊤)
    {t : ℝ≥0} (ht : startAt E a k ω ≤ t) :
    carriedIncrement E a k t ω = E.observed.path a t ω - E.observed.path a (startAt E a k ω) ω := by
  unfold carriedIncrement stoppedProcess
  rw [trialStart_eq E a h, ← WithTop.coe_min, untopA_coe_nnreal, min_eq_right ht]

/-- The reference's full writer at relative time `u`. -/
def referenceWriter (drift : MindDriftData (Fin (N a)) (n a) (V a) (Λ a))
    (path : C(ℝ≥0, MindState (Fin (N a)) (n a) (V a) (Λ a)))
    (input mode : ℝ≥0 → Fin (N a) → ℝ) (u : ℝ) : MindState (Fin (N a)) (n a) (V a) (Λ a) :=
  assembledDrift drift (input u.toNNReal) (mode u.toNNReal) (path u.toNNReal)

/-- The cumulative price of the innovation budgets over a window. -/
def windowPrice {I : Type*} [Fintype I] (b G : I → ℝ) (h : ℝ≥0) : ℝ :=
  ∑ c, 2 * Real.exp (-(b c) ^ 2 / (2 * (G c ^ 2 * h)))

/-- The conditional native-act certificate at the `k`-th choice. Its
enclosure carries the priced conditional preparation and input allowance at
every unresolved history; the reference, writer and row bounds, box closure
and read margins are the entry's stated application conditions. The
corridor, the native act and its conditional chance are derived. -/
structure ChoiceCertificate (answer : Ω → ℕ → Fin (N a)) (k : ℕ) where
  /-- Window length, relative to the start of the choice. -/
  h : ℝ≥0
  h_pos : 0 < h
  /-- Conditional enclosure allowance. -/
  ε : ℝ
  ε_nonneg : 0 ≤ ε
  enclosure : Set Ω
  enclosure_mass : ∀ S, MeasurableSet[trialFiltration E.observed a k] S →
    S ⊆ (criterionFinished (correct E.observed a answer) 32 k)ᶜ ∩
      {ω | trialStart E.observed a k ω < ⊤} →
    (1 - ε) * μ.real S ≤ μ.real (S ∩ enclosure)
  /-- A verified noiseless full-writer reference over the window. -/
  path : Ω → C(ℝ≥0, MindState (Fin (N a)) (n a) (V a) (Λ a))
  input : Ω → ℝ≥0 → Fin (N a) → ℝ
  mode : Ω → ℝ≥0 → Fin (N a) → ℝ
  normal : ∀ ω, NormalPath h.coe_nonneg (E.normal.range a).lower (E.normal.range a).upper
    (onHorizon (H := h) (path ω))
  integrable : ∀ ω, IntervalIntegrable
    (referenceWriter a (E.observed.member a).drift (path ω) (input ω) (mode ω)) volume 0 h
  equation : ∀ ω (s : HorizonTime h), path ω ⟨s, s.property.1⟩ = path ω 0 +
    (∫ u in (0 : ℝ)..(s : ℝ),
      referenceWriter a (E.observed.member a).drift (path ω) (input ω) (mode ω) u) +
    (normal ω).correction s
  /-- Entering, writer, row and box allowances. -/
  d0 : ℝ
  L : ℝ
  Δ : ℝ
  ρ : ℝ≥0
  budget : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ
  rowBound : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ
  budget_pos : ∀ c, 0 < budget c
  rowBound_pos : ∀ c, 0 < rowBound c
  d0_nonneg : 0 ≤ d0
  L_nonneg : 0 ≤ L
  Δ_nonneg : 0 ≤ Δ
  forcing : Ω → ℝ → ℝ
  forcing_integrable : ∀ ω ∈ enclosure, IntervalIntegrable (forcing ω) volume 0 h
  forcing_budget : ∀ ω ∈ enclosure, ∀ s : HorizonTime h,
    (∫ u in (0 : ℝ)..(s : ℝ), forcing ω u) ≤ Δ
  start : ∀ ω ∈ enclosure,
    ‖E.observed.path a (startAt E a k ω) ω - path ω 0‖ ≤ d0
  writer : ∀ ω ∈ enclosure, ∀ s : HorizonTime h,
    ‖E.observed.path a (startAt E a k ω + ⟨s, s.property.1⟩) ω -
      E.observed.path a (startAt E a k ω) ω‖ ≤ ρ →
    ‖nativeWriter E a ω ((startAt E a k ω : ℝ) + s) -
      referenceWriter a (E.observed.member a).drift (path ω) (input ω) (mode ω) s‖ ≤
      L * ‖E.observed.path a (startAt E a k ω + ⟨s, s.property.1⟩) ω -
        path ω ⟨s, s.property.1⟩‖ + forcing ω s
  row : ∀ ω ∈ enclosure, ∀ t : ℝ≥0, startAt E a k ω < t → t ≤ startAt E a k ω + h →
    ‖E.observed.path a t ω - E.observed.path a (startAt E a k ω) ω‖ ≤ ρ → ∀ c,
      ∑ j, ((E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2 ≤
          rowBound c ^ 2
  box : ∀ ω ∈ enclosure, ∀ s : HorizonTime h,
    ‖path ω ⟨s, s.property.1⟩ - path ω 0‖ + d0 + corridorError h d0 ‖budget‖ L Δ < ρ
  /-- Read Lipschitz bounds near the reference and its race margins. -/
  guardL : Fin (N a) → ℝ
  scoreL : Fin (N a) → ℝ
  guardL_nonneg : ∀ i, 0 ≤ guardL i
  scoreL_nonneg : ∀ i, 0 ≤ scoreL i
  readGuard : ∀ ω ∈ enclosure, ∀ s : HorizonTime h, ∀ z,
    ‖z - path ω ⟨s, s.property.1⟩‖ ≤ corridorError h d0 ‖budget‖ L Δ → ∀ i,
    |(E.observed.member a).reads.guards false (physicalRetract z) i -
      (E.observed.member a).reads.guards false
        (physicalRetract (path ω ⟨s, s.property.1⟩)) i| ≤
      guardL i * ‖z - path ω ⟨s, s.property.1⟩‖
  readScore : ∀ ω ∈ enclosure, ∀ s : HorizonTime h, ∀ z,
    ‖z - path ω ⟨s, s.property.1⟩‖ ≤ corridorError h d0 ‖budget‖ L Δ → ∀ i,
    |(E.observed.member a).reads.scores false (physicalRetract z) i -
      (E.observed.member a).reads.scores false
        (physicalRetract (path ω ⟨s, s.property.1⟩)) i| ≤
      scoreL i * ‖z - path ω ⟨s, s.property.1⟩‖
  lower : ℝ
  upper : ℝ
  lower_nonneg : 0 ≤ lower
  lower_upper : lower ≤ upper
  upper_le : upper ≤ h
  /-- The next search opens within the window: after the refractory pause
  following the preceding act, and after the entering release. -/
  pause_le : k ≠ 0 → (E.observed.member a).pause false ≤ upper
  entering : ∀ ω ∈ enclosure,
    ((E.observed.release a ω false : ℝ≥0) : ℝ) ≤ (startAt E a k ω : ℝ) + upper
  quiet : ∀ ω ∈ enclosure, ∀ s : HorizonTime h,
    (if k = 0 then 0 else (E.observed.member a).pause false) ≤ (s : ℝ) → (s : ℝ) < lower →
    ∀ i, (E.observed.member a).reads.guards false
      (physicalRetract (path ω ⟨s, s.property.1⟩)) i <
      -guardL i * corridorError h d0 ‖budget‖ L Δ
  qualifies : ∀ ω ∈ enclosure, ∀ s : HorizonTime h, (s : ℝ) = upper →
    guardL (answer ω k) * corridorError h d0 ‖budget‖ L Δ ≤
      (E.observed.member a).reads.guards false
        (physicalRetract (path ω ⟨s, s.property.1⟩)) (answer ω k)
  rivals : ∀ ω ∈ enclosure, ∀ s : HorizonTime h, lower ≤ (s : ℝ) → (s : ℝ) ≤ upper →
    ∀ j, j ≠ answer ω k →
    -guardL j * corridorError h d0 ‖budget‖ L Δ ≤ (E.observed.member a).reads.guards false
      (physicalRetract (path ω ⟨s, s.property.1⟩)) j →
    guardL (answer ω k) * corridorError h d0 ‖budget‖ L Δ ≤
      (E.observed.member a).reads.guards false
        (physicalRetract (path ω ⟨s, s.property.1⟩)) (answer ω k) ∧
    (scoreL j + scoreL (answer ω k)) * corridorError h d0 ‖budget‖ L Δ <
      (E.observed.member a).reads.scores false
        (physicalRetract (path ω ⟨s, s.property.1⟩)) (answer ω k) -
      (E.observed.member a).reads.scores false
        (physicalRetract (path ω ⟨s, s.property.1⟩)) j

namespace ChoiceCertificate
variable {E a} {answer : Ω → ℕ → Fin (N a)} {k : ℕ}

/-- The corridor width. -/
def error (Z : ChoiceCertificate E a answer k) : ℝ :=
  corridorError Z.h Z.d0 ‖Z.budget‖ Z.L Z.Δ

/-- The complete failure allowance: the conditional enclosure allowance and
the conditional innovation prices of every coordinate. -/
def failure (Z : ChoiceCertificate E a answer k) : ℝ :=
  min 1 (Z.ε + windowPrice Z.budget Z.rowBound Z.h)

end ChoiceCertificate
end
end MindFormal.A909EvocationLaws
