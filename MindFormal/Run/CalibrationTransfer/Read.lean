import MindFormal.Run.CalibrationTransfer.Closure
import MindFormal.Tools.CalibrationTransfer.Reference
import MindFormal.Equations.ComparisonLoad
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- Deterministic coefficient calculation and reference equation for U15.
The reference is the same-domain reflected scalar equation, not a supplied
error bound. Every possible focus mode and allowed input is tested on the
proposed full state box, retaining all gain, value and trace coordinates. -/
structure ProfileData (C : CertificateData E a H) where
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
  reference : Fin (N a) → C(HorizonTime (H : ℝ), ℝ)
  reference_start : ∀ i, reference i ⟨0, le_rfl, H.coe_nonneg⟩ =
    rangeProject ((E.normal.range a).lower (.inr (.inl i)))
      ((E.normal.range a).upper (.inr (.inl i))) (start i)
  reference_dynamics : ∀ i, NormalDynamics H.coe_nonneg
    ((E.normal.range a).lower (.inr (.inl i))) ((E.normal.range a).upper (.inr (.inl i)))
    (reference i) 0 (fun s ↦ (E.observed.member a).activity.ν *
      (cellProfile cut (fun k ↦ normalizedTarget (E.observed.member a).activity.σ
        (E.observed.member a).activity.g (load k) i) cells s -
          (reference i).IccExtend H.coe_nonneg s))

namespace ProfileData
variable {C : CertificateData E a H} (P : ProfileData C)

def cellTarget (i : Fin (N a)) (k : ℕ) : ℝ :=
  normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g (P.load k) i

def targetError (i : Fin (N a)) (k : ℕ) : ℝ :=
  comparisonTargetError (E.observed.member a).activity.σ (P.load k) (P.loadError k) i

def unreflected (i : Fin (N a)) (t : ℝ) : ℝ :=
  piecewiseComparison (E.observed.member a).activity.ν (P.start i) P.cut (P.cellTarget i) P.cells t

/-- Explicit deterministic discrepancy between the chosen same-domain
reference and the displayed unreflected partitioned convolution. -/
def boundaryDefect (i : Fin (N a)) (t : HorizonTime (H : ℝ)) : ℝ :=
  |P.reference i t - P.unreflected i t|

def reflectedError (i : Fin (N a)) (t : ℝ) : ℝ :=
  transferBill (E.observed.member a).activity.ν (P.startError i) P.cut (P.targetError i)
    P.cells t + 4 * C.allowance (.inr (.inl i))

def readError (i : Fin (N a)) (t : HorizonTime (H : ℝ)) : ℝ :=
  P.reflectedError i t + P.boundaryDefect i t

theorem target_cell {ω : Ω} (hω : ω ∈ C.stream) (G : NativeGeometry E a H ω)
    (hbox : ∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω))
    (i : Fin (N a)) (k : ℕ) (hk : k < P.cells) (s : ℝ)
    (hs : s ∈ Ioo (P.cut k) (P.cut (k + 1))) :
    |target E.observed a s.toNNReal ω i - cellProfile P.cut (P.cellTarget i) P.cells s| ≤
      P.targetError i k := by
  have hs0 : 0 ≤ s := (P.first ▸ P.ordered (Nat.zero_le k)).trans hs.1.le
  have hsH : s ≤ H := hs.2.le.trans (P.last ▸ P.ordered (Nat.succ_le_of_lt hk))
  have hsH' : s.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr hsH
  rw [cellProfile_cell P.cut P.ordered (P.cellTarget i) hk hs]
  apply comparison_target_bound (E.observed.member a).activity.σ_pos
    (support E.observed a s.toNNReal ω) (P.load k) (P.loadError k)
    (fun _ ↦ (E.observed.member a).drift.transform.nonneg _) (P.load_nonneg k)
  intro j
  apply P.support_bound k hk s.toNNReal (by rwa [Real.coe_toNNReal _ hs0]) hsH'
    _ (G.physical _) (hbox _ hsH') _ (C.input_envelope ω hω _ hsH')
    (E.observed.input_nonnegative _ ω a) _ (E.observed.rawMode_binary _ ω a) j

/-- The usual nonnegative half-line has no deterministic boundary
bill. This follows from the compatible explicit convolution and uniqueness
of the deterministic normal equation, rather than a supplied zero defect. -/
theorem boundary_zero_halfline (i : Fin (N a))
    (hl : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hu : (E.normal.range a).upper (.inr (.inl i)) = none)
    (t : HorizonTime (H : ℝ)) : P.boundaryDefect i t = 0 := by
  let T := cellProfile P.cut (P.cellTarget i) P.cells
  have hT := cellProfile_integrable P.cut (P.cellTarget i) P.cells (H : ℝ)
  let y := convolutionCurve H.coe_nonneg (E.observed.member a).activity.ν (P.start i) T hT
  have hnn : ∀ s : HorizonTime (H : ℝ), 0 ≤ y s :=
    convolutionCurve_nonneg H.coe_nonneg (E.observed.member a).activity.ν_pos.le
      (P.start_nonneg i) T hT (cellProfile_nonneg _ _ _ (by
        intro k
        exact le_max_right _ _))
  obtain ⟨hy⟩ := convolution_dynamics H.coe_nonneg (E.observed.member a).activity.ν
    (P.start i) T hT ((E.normal.range a).lower (.inr (.inl i)))
      ((E.normal.range a).upper (.inr (.inl i))) (by
        intro b hb s
        have he : b = 0 := Option.some.inj (hb.symm.trans hl)
        simpa only [he, y, convolutionCurve, ContinuousMap.coe_mk] using hnn s)
      (by intro b hb; rw [hu] at hb; cases hb)
  have h0 : P.reference i ⟨0, le_rfl, H.coe_nonneg⟩ = y ⟨0, le_rfl, H.coe_nonneg⟩ := by
    rw [P.reference_start, hl, hu]
    simp only [y, convolutionCurve_zero, rangeProject, max_eq_right (P.start_nonneg i)]
  have he := reference_unique H.coe_nonneg (E.observed.member a).activity.ν_pos
    _ _ (P.reference i) y T hT (P.reference_dynamics i) hy h0
  have hs := cellProfile_solution (start := P.start i)
    (E.observed.member a).activity.ν_pos P.cut P.cells
    P.ordered P.first P.last (P.cellTarget i) t.property
  unfold boundaryDefect unreflected
  rw [he]
  change |expConv (E.observed.member a).activity.ν (P.start i) T t - _| = 0
  rw [hs, sub_self, abs_zero]

/-- On the already constructed event, support coefficients imply the full
reflected and unreflected activity estimates at every horizon time. -/
theorem path_error {ω : Ω} (hω : ω ∈ C.stream) (G : NativeGeometry E a H ω)
    (hbox : ∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω))
    (hw : ∀ t ≤ H, ∀ c,
      |CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω| < C.allowance c)
    (i : Fin (N a)) (t : HorizonTime (H : ℝ)) :
    |activity E.observed a t.val.toNNReal ω i - P.reference i t| ≤ P.reflectedError i t ∧
      |activity E.observed a t.val.toNNReal ω i - P.unreflected i t| ≤ P.readError i t := by
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inl i)
  let T : ℝ → ℝ := fun s ↦ target E.observed a s.toNNReal ω i
  have he (s : HorizonTime (H : ℝ)) : writer E a ω s.val.toNNReal c =
      (E.observed.member a).activity.ν * (T s - nativeCoordinate E a H ω c s) := rfl
  have hstart : |nativeCoordinate E a H ω c ⟨0, le_rfl, H.coe_nonneg⟩ -
      P.reference i ⟨0, le_rfl, H.coe_nonneg⟩| ≤ P.startError i := by
    rw [P.reference_start]
    exact (rangeProject_error _ _ _ _ (fun b hb ↦ (G.dynamics c).lower_bound b hb _)
      (fun b hb ↦ (G.dynamics c).upper_bound b hb _)).trans (by
        simpa only [nativeCoordinate, c, ContinuousMap.coe_mk, activity, mindActivity,
          Real.toNNReal_zero] using P.entering ω hω i)
  have hh := partition_tube H.coe_nonneg (E.observed.member a).activity.ν_pos
    _ _ (nativeCoordinate E a H ω c) (P.reference i) (G.noise c) T
    (cellProfile P.cut (P.cellTarget i) P.cells)
    ((G.dynamics c).linearize T he) (P.reference_dynamics i)
    ((G.dynamics c).target_integrable (E.observed.member a).activity.ν_pos.ne' T he)
    (cellProfile_integrable _ _ _ _) (C.allowance_pos c).le (P.error_nonneg i) hstart
    P.cut P.cells P.ordered P.first P.last (P.targetError i)
    (P.target_cell hω G hbox i) t (by
      intro s _
      rw [G.noise_zero, sub_zero, G.noise_actual]
      exact (hw s.val.toNNReal (Real.toNNReal_le_iff_le_coe.mpr s.property.2) c).le)
  refine ⟨hh, add_boundary hh⟩

/-- Fixed unit, interpreted probabilities and sign margins are evaluated
on the same original-noise event, with a single union failure bill. -/
def ReadConclusions (χ : ℝ) (p : Fin (N a) → ℝ) (ω : Ω) : Prop :=
  ∀ t : HorizonTime (H : ℝ), ∀ i,
    |activity E.observed a t.val.toNNReal ω i - P.reference i t| ≤ P.reflectedError i t ∧
    |activity E.observed a t.val.toNNReal ω i - P.unreflected i t| ≤ P.readError i t ∧
    |likelihood E.observed a χ t.val.toNNReal ω i - P.unreflected i t / χ| ≤ P.readError i t / χ ∧
    max (|P.unreflected i t / χ - p i| - P.readError i t / χ) 0 ≤
      |likelihood E.observed a χ t.val.toNNReal ω i - p i| ∧
    |likelihood E.observed a χ t.val.toNNReal ω i - p i| ≤
      |P.unreflected i t / χ - p i| + P.readError i t / χ ∧
    (P.readError i t / χ < P.unreflected i t / χ - p i →
      p i < likelihood E.observed a χ t.val.toNNReal ω i) ∧
    (P.readError i t / χ < p i - P.unreflected i t / χ →
      likelihood E.observed a χ t.val.toNNReal ω i < p i)

theorem native_read [Countable J] {χ : ℝ} (hχ : 0 < χ) (p : Fin (N a) → ℝ) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.stream ∧
      1 - C.errorProbability ≤ μ.real good ∧ ∀ ω ∈ good,
        (H : WithTop ℝ≥0) < C.stop ω ∧
        (∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) ∧
        P.ReadConclusions χ p ω ∧
        (∀ t ≤ H, E.observed.rawMode t ω a =
          residualPulse (E.observed.pulseRemaining a ω) ((E.observed.member a).pause true)
            (E.observed.records H ω a true).val t) ∧
        ∀ t : ℝ≥0, E.observed.input t ω = E.receipts.emit t
          (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω := by
  obtain ⟨good, hm, hs, hp, hg⟩ := C.native_event
  refine ⟨good, hm, hs, hp, ?_⟩
  intro ω hω
  let G := Classical.choice (hg ω hω).1
  have hb : ∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω) :=
    fun t ht ↦ ((hg ω hω).2.2 t ht).1
  have hw := fun t ht ↦ ((hg ω hω).2.2 t ht).2
  refine ⟨(hg ω hω).2.1, hb, ?_, ?_, fun t ↦ receipt_identity E t ω⟩
  · intro t i
    have hh := P.path_error (hs hω) G hb hw i t
    exact ⟨hh.1, hh.2, read_transfer hχ hh.2⟩
  · intro t ht
    exact focus_identity E.observed a ω ht

end ProfileData
end
end MindFormal.CalibrationTransfer
