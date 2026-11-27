import MindFormal.Run.CalibrationTransfer.Read
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- U15 on EQUATIONS' ordinary ranges: activities reflect at zero;
relations and every vector-value coordinate have no floor or cap. The
writer closure is the printed |start| + H F + b bound. The box is a
stopping device, not a boundary imposed on the native equation. All input,
mode, coefficient and original-loading bounds are primitive data; no
successful event, valid enclosure or no-exit statement is assumed. -/
structure OrdinaryCertificateData (a : A) (H : ℝ≥0) where
  ordinary_lower : (E.normal.range a).lower = fun c ↦ if mindFloor c then some 0 else none
  ordinary_upper : (E.normal.range a).upper = fun _ ↦ none
  (X W v R : ℝ)
  X_pos : 0 < X
  W_pos : 0 < W
  v_pos : 0 < v
  trace_cap : X ≤ R
  (allowance cap drift : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
  allowance_pos : ∀ c, 0 < allowance c
  cap_nonneg : ∀ c, 0 ≤ cap c
  trace_cap_zero : ∀ i l, cap (.inr (.inr (.inr (i, l)))) = 0
  drift_nonneg : ∀ c, IsWriter c → 0 ≤ drift c
  energy : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ≥0 → ℝ≥0∞
  energy_budget : ∀ c, (∫⁻ t in Ioc 0 H, energy c t
    ∂MathFin.ItoIntegralL2.timeMeasure) ≤ ENNReal.ofReal (cap c)
  inputs : ℝ≥0 → Set (Fin (N a) → ℝ)
  stream : Set Ω
  stream_measurable : MeasurableSet stream
  failure : ℝ
  stream_mass : 1 - failure ≤ μ.real stream
  input_envelope : ∀ ω ∈ stream, ∀ t ≤ H, E.observed.input t ω a ∈ inputs t
  trace_start : ∀ ω ∈ stream, ∀ i l, mindTrace (E.observed.path a 0 ω) i l ≤ R
  activity_close : ∀ ω ∈ stream, ∀ i,
    max (activity E.observed a 0 ω i) (1 - (E.observed.member a).activity.g) +
      4 * allowance (.inr (.inl i)) < X
  writer_close : ∀ ω ∈ stream, ∀ c, IsWriter c →
    |E.observed.path a 0 ω c| + (H : ℝ) * drift c + allowance c < boxScale X W v c
  drift_bound : ∀ t ≤ H, ∀ s, PhysicalMindState s → InCertificateBox X W v R s →
    ∀ u ∈ inputs t, 0 ≤ u → ∀ q : Fin (N a) → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ c, IsWriter c → |assembledDrift (E.observed.member a).drift u q s c| ≤ drift c
  energy_bound : ∀ t ≤ H, ∀ s, PhysicalMindState s → InCertificateBox X W v R s →
    ∀ u ∈ inputs t, 0 ≤ u → ∀ q : Fin (N a) → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ c, ∑' j, ‖(E.observed.member a).amplitude (s, u, q) c j‖ₑ ^ 2 ≤ energy c t

namespace OrdinaryCertificateData
variable (C : OrdinaryCertificateData (E := E) a H)

include C in
theorem activity_lower (i : Fin (N a)) :
    (E.normal.range a).lower (.inr (.inl i)) = some 0 := by
  rw [C.ordinary_lower]
  simp [mindFloor]

include C in
theorem activity_upper (i : Fin (N a)) :
    (E.normal.range a).upper (.inr (.inl i)) = none := by
  exact congrFun C.ordinary_upper _

include C in
theorem writer_factor (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hc : IsWriter c) :
    reflectionFactor ((E.normal.range a).lower c) ((E.normal.range a).upper c) = 1 := by
  rw [C.ordinary_lower, C.ordinary_upper]
  rcases c with ij | i | ibτ | il
  · simp [mindFloor, reflectionFactor]
  · exact hc.elim
  · simp [mindFloor, reflectionFactor]
  · exact hc.elim

/-- The general normal-equation certificate specializes without changing
any primitive price, bound, clock, coefficient or original innovation. -/
def toCertificate : CertificateData E a H where
  X := C.X
  W := C.W
  v := C.v
  R := C.R
  X_pos := C.X_pos
  W_pos := C.W_pos
  v_pos := C.v_pos
  trace_cap := C.trace_cap
  allowance := C.allowance
  cap := C.cap
  drift := C.drift
  allowance_pos := C.allowance_pos
  cap_nonneg := C.cap_nonneg
  trace_cap_zero := C.trace_cap_zero
  drift_nonneg := C.drift_nonneg
  energy := C.energy
  energy_budget := C.energy_budget
  inputs := C.inputs
  stream := C.stream
  stream_measurable := C.stream_measurable
  failure := C.failure
  stream_mass := C.stream_mass
  input_envelope := C.input_envelope
  trace_start := C.trace_start
  activity_close := C.activity_close
  writer_close := by
    intro ω hω c hc
    rw [C.writer_factor c hc, one_mul]
    simpa only [add_assoc] using C.writer_close ω hω c hc
  drift_bound := C.drift_bound
  energy_bound := C.energy_bound

end OrdinaryCertificateData

/-- The printed partition, complete support coefficients and entering
uncertainty. The deterministic comparison is constructed below, so neither
its equation nor a boundary discrepancy is required from the caller. -/
structure OrdinaryProfileData (C : OrdinaryCertificateData (E := E) a H) where
  cells : ℕ
  cut : ℕ → ℝ
  ordered : Monotone cut
  first : cut 0 = 0
  last : cut cells = H
  (load loadError : ℕ → Fin (N a) → ℝ)
  load_nonneg : ∀ k i, 0 ≤ load k i
  (start startError : Fin (N a) → ℝ)
  start_nonneg : ∀ i, 0 ≤ start i
  error_nonneg : ∀ i, 0 ≤ startError i
  entering : ∀ ω ∈ C.stream, ∀ i, |activity E.observed a 0 ω i - start i| ≤ startError i
  support_bound : ∀ k < cells, ∀ t : ℝ≥0, (t : ℝ) ∈ Ioo (cut k) (cut (k + 1)) →
    t ≤ H → ∀ s, PhysicalMindState s → InCertificateBox C.X C.W C.v C.R s →
    ∀ u ∈ C.inputs t, 0 ≤ u → ∀ q : Fin (N a) → ℝ,
    (∀ i, q i ∈ ({0, 1} : Set ℝ)) → ∀ i,
      |assembledInputs (E.observed.member a).drift u q s i - load k i| ≤ loadError k i

namespace OrdinaryProfileData
variable {C : OrdinaryCertificateData (E := E) a H} (P : OrdinaryProfileData C)

def cellTarget (i : Fin (N a)) (k : ℕ) : ℝ :=
  normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g (P.load k) i

def reference (i : Fin (N a)) : C(HorizonTime (H : ℝ), ℝ) :=
  convolutionCurve H.coe_nonneg (E.observed.member a).activity.ν (P.start i)
    (cellProfile P.cut (P.cellTarget i) P.cells) (cellProfile_integrable _ _ _ _)

theorem reference_nonneg (i : Fin (N a)) (t : HorizonTime (H : ℝ)) :
    0 ≤ P.reference i t :=
  convolutionCurve_nonneg H.coe_nonneg (E.observed.member a).activity.ν_pos.le
    (P.start_nonneg i) _ _ (cellProfile_nonneg _ _ _ (fun _ ↦ le_max_right _ _)) t

theorem reference_dynamics_exists (i : Fin (N a)) :
    Nonempty (NormalDynamics H.coe_nonneg
      ((E.normal.range a).lower (.inr (.inl i))) ((E.normal.range a).upper (.inr (.inl i)))
      (P.reference i) 0 (fun s ↦ (E.observed.member a).activity.ν *
        (cellProfile P.cut (P.cellTarget i) P.cells s -
          (P.reference i).IccExtend H.coe_nonneg s))) := by
  apply convolution_dynamics
  · intro b hb s
    have he : b = 0 := Option.some.inj (hb.symm.trans (C.activity_lower i))
    simpa only [he, reference, convolutionCurve, ContinuousMap.coe_mk]
      using P.reference_nonneg i s
  · intro b hb
    rw [C.activity_upper i] at hb
    cases hb

/-- The nonnegative explicit convolution has zero deterministic normal
pushes. This construction does not remove the actual activity's regulator. -/
def toProfile : ProfileData C.toCertificate where
  cells := P.cells
  cut := P.cut
  ordered := P.ordered
  first := P.first
  last := P.last
  load := P.load
  loadError := P.loadError
  load_nonneg := P.load_nonneg
  start := P.start
  startError := P.startError
  start_nonneg := P.start_nonneg
  error_nonneg := P.error_nonneg
  entering := P.entering
  support_bound := P.support_bound
  reference := P.reference
  reference_start := by
    intro i
    rw [C.activity_lower i, C.activity_upper i]
    simp only [reference, convolutionCurve_zero, rangeProject,
      max_eq_right (P.start_nonneg i)]
  reference_dynamics := fun i ↦ Classical.choice (P.reference_dynamics_exists i)

def comparison (i : Fin (N a)) (t : ℝ) : ℝ :=
  piecewiseComparison (E.observed.member a).activity.ν (P.start i) P.cut (P.cellTarget i) P.cells t

def targetError (i : Fin (N a)) (k : ℕ) : ℝ :=
  comparisonTargetError (E.observed.member a).activity.σ (P.load k) (P.loadError k) i

/-- Exactly U15: discounted entering error, every full-pool target cell,
and 4b for the actual ordinary activity floor. No cap or boundary term. -/
def error (i : Fin (N a)) (t : ℝ) : ℝ :=
  transferBill (E.observed.member a).activity.ν (P.startError i) P.cut (P.targetError i)
    P.cells t + 4 * C.allowance (.inr (.inl i))

theorem reference_eq (i : Fin (N a)) (t : HorizonTime (H : ℝ)) :
    P.reference i t = P.comparison i t :=
  cellProfile_solution (start := P.start i) (E.observed.member a).activity.ν_pos
    P.cut P.cells P.ordered P.first P.last (P.cellTarget i) t.property

theorem error_eq (i : Fin (N a)) (t : HorizonTime (H : ℝ)) :
    P.toProfile.readError i t = P.error i t := by
  rw [ProfileData.readError,
    P.toProfile.boundary_zero_halfline i (C.activity_lower i) (C.activity_upper i), add_zero]
  rfl

/-- The actual read at each time uses the one fixed chi. Complete-pool
reference error, both discrepancy bounds and both strict sign margins hold
on the same event. A thin margin asserts neither sign. -/
def ReadConclusions (χ : ℝ) (p : Fin (N a) → ℝ) (ω : Ω) : Prop :=
  ∀ t : HorizonTime (H : ℝ), ∀ i,
    |activity E.observed a t.val.toNNReal ω i - P.comparison i t| ≤ P.error i t ∧
    |likelihood E.observed a χ t.val.toNNReal ω i - P.comparison i t / χ| ≤ P.error i t / χ ∧
    max (|P.comparison i t / χ - p i| - P.error i t / χ) 0 ≤
      |likelihood E.observed a χ t.val.toNNReal ω i - p i| ∧
    |likelihood E.observed a χ t.val.toNNReal ω i - p i| ≤
      |P.comparison i t / χ - p i| + P.error i t / χ ∧
    (P.error i t / χ < P.comparison i t / χ - p i →
      p i < likelihood E.observed a χ t.val.toNNReal ω i) ∧
    (P.error i t / χ < p i - P.comparison i t / χ →
      likelihood E.observed a χ t.val.toNNReal ω i < p i)

/-- Finite original Brownian families, all native writers and clocks.
The shared event is derived from coefficients and stopped brackets; strict
ordinary closure then excludes exit. The complete error has no boundary bill. -/
theorem native_read [Finite J] {χ : ℝ} (hχ : 0 < χ) (p : Fin (N a) → ℝ) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.stream ∧
      1 - C.toCertificate.errorProbability ≤ μ.real good ∧ ∀ ω ∈ good,
        (H : WithTop ℝ≥0) < C.toCertificate.stop ω ∧
        (∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) ∧
        P.ReadConclusions χ p ω ∧
        (∀ t ≤ H, E.observed.rawMode t ω a =
          residualPulse (E.observed.pulseRemaining a ω) ((E.observed.member a).pause true)
            (E.observed.records H ω a true).val t) ∧
        ∀ t : ℝ≥0, E.observed.input t ω = E.receipts.emit t
          (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω := by
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨good, hm, hs, hp, hg⟩ := P.toProfile.native_read hχ p
  refine ⟨good, hm, hs, hp, ?_⟩
  intro ω hω
  obtain ⟨hexit, hbox, hr, hfocus, hreceipt⟩ := hg ω hω
  refine ⟨hexit, hbox, ?_, hfocus, hreceipt⟩
  intro t i
  have hh := (hr t i).2
  rw [P.error_eq i t] at hh
  exact hh

end OrdinaryProfileData
end
end MindFormal.CalibrationTransfer
