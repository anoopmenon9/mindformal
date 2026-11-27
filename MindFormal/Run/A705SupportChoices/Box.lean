import MindFormal.Run.A705SupportChoices.Writers
import MindFormal.Run.A595Finite.Template

set_option linter.style.header false

/-! 16.24 DW4.1--DW4.3 on a supplied admitted complete continuation. `Box` holds
only primitive data: the proposed box, the received-input envelope with its
failure, the entering preparation with its failure, DW4.1's bounds on the
drive, presence, actual gain, D4 presence derivative, every primary delivery and
III's response, the excursion allowances and DW4.3's strict closures. The II/III
writer bounds are derived from these (`DW4.1`), never supplied. The box is a
stopping region, not a cap: links and values stay signed and unbounded, and
activity reflects only at zero. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- DW4's primitive box data on one mind of a complete continuation. -/
structure Box (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) where
  floor : OrdinaryFloor E a
  (X Xr W v : ℝ)
  X_pos : 0 < X
  W_pos : 0 < W
  v_pos : 0 < v
  trace_cap : X ≤ Xr
  /-- The supplied bounded received-input region. -/
  inputs : Set (Fin (N a) → ℝ)
  received : Set Ω
  received_measurable : MeasurableSet received
  inputFailure : ℝ
  received_mass : 1 - inputFailure ≤ μ.real received
  input : ∀ ω ∈ received, ∀ t ≤ H, E.observed.input t ω a ∈ inputs
  /-- The entering preparation, with its own (possibly random) failure. -/
  prepared : Set Ω
  prepared_measurable : MeasurableSet prepared
  prepFailure : ℝ
  prepared_mass : 1 - prepFailure ≤ μ.real prepared
  trace_start : ∀ ω ∈ prepared, ∀ i l, mindTrace (E.observed.path a 0 ω) i l ≤ Xr
  (e C M Cdot : ℝ)
  κ : Fin (n a) → ℝ
  K : Fin (n a) → V a → ℝ
  drive : ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 X Xr W v s →
    ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ inputs →
    (∀ i, q i ∈ ({0, 1} : Set ℝ)) → ∀ i,
      |(E.observed.member a).drive (u i) (q i) (mindValue s i)| ≤ e
  presence : ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 X Xr W v s → ∀ j,
    |(E.observed.member a).presence (mindTrace s j)| ≤ C
  gain : ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 X Xr W v s →
    ∀ u : Fin (N a) → ℝ, 0 ≤ u → u ∈ inputs →
    |(E.observed.member a).gain
      (fun τ b ↦ |assembledResidual (E.observed.member a).drift u s τ b|)| ≤ M
  rate : ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 X Xr W v s → ∀ j,
    |assembledPresenceRate (E.observed.member a).drift s j| ≤ Cdot
  delivery : ∀ u : Fin (N a) → ℝ, 0 ≤ u → u ∈ inputs → ∀ b,
    |(E.observed.member a).drift.reward u b| ≤ κ b
  response : ∀ τ b (z : Fin (n a) → ℝ),
    (∀ b', |z b'| ≤ surpriseRadius (κ b') Cdot C v ((E.observed.member a).τ τ) (N a)) →
      |(E.observed.member a).response z b| ≤ K b τ
  allowance : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ
  allowance_nonneg : ∀ c, 0 ≤ allowance c
  activity_close : ∀ ω ∈ prepared, ∀ i,
    max (mindActivity (E.observed.path a 0 ω) i) (1 - (E.observed.member a).activity.g) +
      2 * allowance (.inr (.inl i)) < X
  relation_close : ∀ ω ∈ prepared, ∀ i j,
    |mindRelation (E.observed.path a 0 ω) i j| +
      H * writerBound (E.observed.member a).β e C M X W (N a) + allowance (.inl (i, j)) < W
  value_close : ∀ ω ∈ prepared, ∀ i b τ,
    |mindValue (E.observed.path a 0 ω) i b τ| + H * (C * (E.observed.member a).η b * K b τ) +
      allowance (.inr (.inr (.inl (i, b, τ)))) < v

namespace Box
variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} (D : Box E a H)

/-- DW4.1's II bound for this box. -/
def FW : ℝ := writerBound (E.observed.member a).β D.e D.C D.M D.X D.W (N a)

/-- DW4.1's III bound for kind `b` and horizon `τ`. -/
def Fv (b : Fin (n a)) (τ : V a) : ℝ := D.C * (E.observed.member a).η b * D.K b τ

def stream : Set Ω := D.received ∩ D.prepared

theorem zero_box : InCorridorBox 0 D.X D.Xr D.W D.v (0 : MindState (Fin (N a)) (n a) (V a) (Λ a)) :=
  ⟨fun _ ↦ ⟨le_rfl, D.X_pos.le⟩, fun _ _ ↦ ⟨le_rfl, D.X_pos.le.trans D.trace_cap⟩,
    fun _ _ ↦ by simp [mindRelation, D.W_pos.le], fun _ _ _ ↦ by simp [mindValue, D.v_pos.le]⟩

/-- DW4.1 on the box: the complete surprise box and both writer bounds, at every
input of the envelope and every binary focus mode. -/
theorem writers (s : MindState (Fin (N a)) (n a) (V a) (Λ a))
    (hs : InCorridorBox 0 D.X D.Xr D.W D.v s) (u q : Fin (N a) → ℝ) (hu : 0 ≤ u)
    (hU : u ∈ D.inputs) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) :
    (∀ τ b, |assembledResidual (E.observed.member a).drift u s τ b| ≤
      surpriseRadius (D.κ b) D.Cdot D.C D.v ((E.observed.member a).τ τ) (N a)) ∧
    (∀ i j, |assembledDrift (E.observed.member a).drift u q s (.inl (i, j))| ≤ D.FW) ∧
    (∀ i b τ, |assembledDrift (E.observed.member a).drift u q s (.inr (.inr (.inl (i, b, τ))))| ≤
      D.Fv b τ) := by
  have hv : ∀ j b τ, |mindValue s j b τ| ≤ D.v := fun j b τ ↦ by
    simpa [mindValue] using hs.2.2.2 j b τ
  have hres : ∀ τ b, |assembledResidual (E.observed.member a).drift u s τ b| ≤
      surpriseRadius (D.κ b) D.Cdot D.C D.v ((E.observed.member a).τ τ) (N a) := fun τ b ↦
    residual_box _ u s D.κ hv (D.presence s hs) (D.rate s hs) (D.delivery u hu hU) τ
      ((E.admitted a).horizon_positive τ) b
  refine ⟨hres, fun i j ↦ ?_, fun i b τ ↦ ?_⟩
  · exact relation_bound _ u q s (E.admitted a).binding_positive.le
      (E.admitted a).binding_lt_one.le hs.1
      (fun i j ↦ by simpa [mindRelation] using hs.2.2.1 i j)
      (D.drive s hs u q hu hU hq) (D.presence s hs) (D.gain s hs u hu hU) i j
  · exact value_bound _ u q s D.K (fun b ↦ ((E.admitted a).learning_positive b).le)
      (D.presence s hs) (fun τ b ↦ D.response τ b _ (fun b' ↦ hres τ b')) i b τ

/-- On a nonempty envelope both DW4.1 bounds are nonnegative wherever a
content exists to carry them. -/
theorem bounds_nonneg {u : Fin (N a) → ℝ} (hu : 0 ≤ u) (hU : u ∈ D.inputs) (i : Fin (N a)) :
    0 ≤ D.FW ∧ ∀ b τ, 0 ≤ D.Fv b τ := by
  have hw := D.writers 0 D.zero_box u 0 hu hU (fun _ ↦ by simp)
  exact ⟨(abs_nonneg _).trans (hw.2.1 i i), fun b τ ↦ (abs_nonneg _).trans (hw.2.2 i b τ)⟩

theorem stream_nonneg {ω : Ω} (hω : ω ∈ D.stream) (i : Fin (N a)) :
    0 ≤ D.FW ∧ ∀ b τ, 0 ≤ D.Fv b τ :=
  D.bounds_nonneg (E.observed.input_nonnegative 0 ω a) (D.input ω hω.1 0 zero_le) i

/-- The installed J12 contract, filled from DW4's primitive data. The writer
bounds enter clipped at zero only so that an empty envelope is admitted; on the
actual stream they are exactly DW4.1's bounds. -/
def parameters : A595Finite.Parameters E a H where
  floor := D.floor
  X := D.X
  Xr := D.Xr
  W := D.W
  v := D.v
  X_pos := D.X_pos
  W_pos := D.W_pos
  v_pos := D.v_pos
  trace_cap := D.trace_cap
  FW := fun _ _ ↦ max D.FW 0
  Fv := fun _ b τ ↦ max (D.Fv b τ) 0
  FW_nonneg := fun _ _ ↦ le_max_right _ _
  Fv_nonneg := fun _ _ _ ↦ le_max_right _ _
  allowance := D.allowance
  allowance_nonneg := D.allowance_nonneg
  stream := D.stream
  measurable := D.received_measurable.inter D.prepared_measurable
  failure := D.inputFailure + D.prepFailure
  mass := by
    have h := measureReal_union_le (μ := μ) D.receivedᶜ D.preparedᶜ
    rw [← compl_inter] at h
    rw [probReal_compl_eq_one_sub (D.received_measurable.inter D.prepared_measurable),
      probReal_compl_eq_one_sub D.received_measurable,
      probReal_compl_eq_one_sub D.prepared_measurable] at h
    have h1 := D.received_mass
    have h2 := D.prepared_mass
    change 1 - (D.inputFailure + D.prepFailure) ≤ μ.real (D.received ∩ D.prepared)
    linarith
  inputs := D.inputs
  input := fun ω hω ↦ D.input ω hω.1
  trace_start := fun ω hω ↦ D.trace_start ω hω.2
  relation := fun s hs u q hu hU hq i j ↦ ((D.writers s hs u q hu hU hq).2.1 i j).trans
    (le_max_left _ _)
  value := fun s hs u q hu hU hq i b τ ↦ ((D.writers s hs u q hu hU hq).2.2 i b τ).trans
    (le_max_left _ _)
  activity_close := fun ω hω ↦ D.activity_close ω hω.2
  relation_close := fun ω hω i j ↦ by
    rw [max_eq_left (D.stream_nonneg hω i).1]
    exact D.relation_close ω hω.2 i j
  value_close := fun ω hω i b τ ↦ by
    rw [max_eq_left ((D.stream_nonneg hω i).2 b τ)]
    exact D.value_close ω hω.2 i b τ

/-- DW4.2's bill for allowances `b_ℓ` and stopped bracket caps `V_ℓ(H)`:
`min(1, Q_u + Q_prep + 2 Σ_ℓ exp(-b_ℓ²/(2V_ℓ(H))))` over the N + N² + N n |T|
activity, relation and value innovations. -/
def bill (cap : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) : ℝ :=
  min 1 (D.inputFailure + D.prepFailure + 2 * ∑ k : A595Finite.Innovation (N a) (n a) (V a),
    Real.exp (-D.allowance (A595Finite.innovationCoordinate k) ^ 2 /
      (2 * cap (A595Finite.innovationCoordinate k))))

theorem rowPrice_le (b V : ℝ) : rowPrice b V ≤ 2 * Real.exp (-b ^ 2 / (2 * V)) := by
  unfold rowPrice
  split_ifs with h
  · positivity
  · exact le_rfl

theorem failure_le (cap : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (Q : A595Finite.Noise D.parameters) (hQ : Q.cap = cap) : Q.failure ≤ D.bill cap := by
  unfold A595Finite.Noise.failure bill
  apply min_le_min_left
  change D.inputFailure + D.prepFailure + _ ≤ _
  rw [add_le_add_iff_left, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ by
    rw [hQ]
    exact rowPrice_le _ _

end Box
end
end MindFormal.A705SupportChoices
