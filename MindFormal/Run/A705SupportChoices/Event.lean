import MindFormal.Run.A705SupportChoices.Box

set_option linter.style.header false

/-! 16.24 DW4.2--DW4.3 on one measurable event: no first exit through H, every
unstopped innovation inside its allowance, activity within `2 b_x` of the
convolution of its own actual target (reflection kept), and both writers
integrated with DW4.1's derived bounds. -/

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
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Content `i`'s complete actual target on the run at real time `s`: its own input,
native focus pulse, links, values and traces in the full pool. -/
def actualTarget (a : A) (ω : Ω) (i : Fin (N a)) (s : ℝ) : ℝ :=
  normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g
    (assembledInputs (E.observed.member a).drift (E.observed.input s.toNNReal ω a)
      (E.observed.rawMode s.toNNReal ω a) (E.observed.path a s.toNNReal ω)) i

/-- DW4.3's `m_i`: the unforced linear equation driven by the actual target, from
the actual initial activity. -/
def unforced (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ) : ℝ :=
  expConv (E.observed.member a).activity.ν (mindActivity (E.observed.path a 0 ω) i)
    (actualTarget E a ω i) t

variable {E} {a : A} {H : ℝ≥0}

theorem realization_target {ω : Ω} (R : SharpRealization E a ω) (i : Fin (N a)) :
    R.path.target i = actualTarget E a ω i := by
  funext s
  simp only [SharpPath.target, actualTarget, R.data, R.input, R.mode, R.state]
  rfl

theorem realization_unforced {ω : Ω} (R : SharpRealization E a ω) (i : Fin (N a)) :
    R.path.targetConv i = unforced E a ω i := by
  funext t
  unfold SharpPath.targetConv unforced
  rw [realization_target R i, R.state, R.data, Real.toNNReal_zero]
  rfl

namespace Box
variable (D : Box E a H)

/-- What DW4.2--DW4.3 deliver at one sample. -/
structure Closed (ω : Ω) : Prop where
  stream : ω ∈ D.stream
  realized : Nonempty (SharpRealization E a ω)
  exit : (H : WithTop ℝ≥0) < D.parameters.stop ω
  box : ∀ t ≤ H, InCorridorBox 0 D.X D.Xr D.W D.v (E.observed.path a t ω)
  innovation : ∀ c (t : ℝ≥0), t ≤ H →
    |CompleteProjection.coordinateInnovation E a c t ω| ≤ D.allowance c
  activity : ∀ i, ∀ t ∈ Icc 0 (H : ℝ),
    |mindActivity (E.observed.path a t.toNNReal ω) i - unforced E a ω i t| ≤
      2 * D.allowance (.inr (.inl i)) ∧
    unforced E a ω i t ≤
      max (mindActivity (E.observed.path a 0 ω) i) (1 - (E.observed.member a).activity.g)
  relation : ∀ i j (t : ℝ≥0), t ≤ H →
    |mindRelation (E.observed.path a t ω) i j - mindRelation (E.observed.path a 0 ω) i j| ≤
      t * D.FW + D.allowance (.inl (i, j))
  value : ∀ i b τ (t : ℝ≥0), t ≤ H →
    |mindValue (E.observed.path a t ω) i b τ - mindValue (E.observed.path a 0 ω) i b τ| ≤
      t * D.Fv b τ + D.allowance (.inr (.inr (.inl (i, b, τ))))

theorem coord_drift {ω : Ω} (R : SharpRealization E a ω) (hω : ω ∈ D.stream)
    (hbox : ∀ t ≤ H, InCorridorBox 0 D.X D.Xr D.W D.v (E.observed.path a t ω))
    {s : ℝ} (hs : s ∈ Icc 0 (H : ℝ)) :
    (∀ i j, |assembledDrift R.path.data (R.path.input s) (R.path.pulse s) (R.path.state s)
      (.inl (i, j))| ≤ D.FW) ∧
    (∀ i b τ, |assembledDrift R.path.data (R.path.input s) (R.path.pulse s) (R.path.state s)
      (.inr (.inr (.inl (i, b, τ))))| ≤ D.Fv b τ) := by
  have hsH := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hw := D.writers _ (hbox _ hsH) _ _ (E.observed.input_nonnegative _ ω a)
    (D.input ω hω.1 _ hsH) (E.observed.rawMode_binary s.toNNReal ω a)
  rw [R.data, R.input, R.mode, R.state]
  exact ⟨hw.2.1, hw.2.2⟩

/-- DW4.2--DW4.3: one measurable event of mass at least one minus DW4.2's bill
carries every closure conclusion. No independence is used; the bracket caps are
the stopped original-row brackets at the artificial first exit. -/
theorem closed_event [Finite J] (cap : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (hcap : ∀ c, 0 ≤ cap c)
    (hbracket : ∀ ω ∈ D.stream, ∀ c, D.parameters.bracket c ω ≤ ENNReal.ofReal (cap c)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.stream ∧
      1 - D.bill cap ≤ μ.real good ∧ ∀ ω ∈ good, D.Closed ω := by
  let Q : A595Finite.Noise D.parameters := ⟨cap, hcap, hbracket⟩
  obtain ⟨good, hm, hs, hp, he⟩ := Q.event
  refine ⟨good, hm, hs, (sub_le_sub_left (D.failure_le cap Q rfl) 1).trans hp, ?_⟩
  intro ω hω
  obtain ⟨R, hx, hb, hn⟩ := he ω hω
  have hstr : ω ∈ D.stream := hs hω
  have hnoise (c) (t : ℝ≥0) (ht : t ≤ H) :
      |CompleteProjection.coordinateInnovation E a c t ω| ≤ D.allowance c := by
    rw [← R.innovation]; exact hn c t ht
  refine ⟨hstr, ⟨R⟩, hx, hb, hnoise, fun i t ht ↦ ⟨?_, ?_⟩, fun i j t ht ↦ ?_, fun i b τ t ht ↦ ?_⟩
  · have h := R.path.activity_near_targetConv i (fun s hs ↦
      hn (.inr (.inl i)) s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)) t ht
    rw [R.state, realization_unforced R i] at h
    exact h
  · have h := R.path.targetConv_le i ht.1
    rw [realization_unforced R i, R.state, R.data, Real.toNNReal_zero] at h
    exact h
  · have h := R.path.coord_bound (.inl (i, j)) rfl t.coe_nonneg (fun s hs ↦
      (D.coord_drift R hstr hb ⟨hs.1.le, hs.2.le.trans ht⟩).1 i j)
    rw [R.state, R.state, Real.toNNReal_coe, Real.toNNReal_zero] at h
    have hd : |R.path.driver t (.inl (i, j))| ≤ D.allowance (.inl (i, j)) := hn (.inl (i, j)) t ht
    change |mindRelation _ i j - mindRelation _ i j| ≤ _ + _ at h
    linarith [mul_comm (t : ℝ) D.FW]
  · have h := R.path.coord_bound (.inr (.inr (.inl (i, b, τ)))) rfl t.coe_nonneg (fun s hs ↦
      (D.coord_drift R hstr hb ⟨hs.1.le, hs.2.le.trans ht⟩).2 i b τ)
    rw [R.state, R.state, Real.toNNReal_coe, Real.toNNReal_zero] at h
    have hd : |R.path.driver t (.inr (.inr (.inl (i, b, τ))))| ≤
        D.allowance (.inr (.inr (.inl (i, b, τ)))) := hn (.inr (.inr (.inl (i, b, τ)))) t ht
    change |mindValue _ i b τ - mindValue _ i b τ| ≤ _ + _ at h
    linarith [mul_comm (t : ℝ) (D.Fv b τ)]

end Box
end
end MindFormal.A705SupportChoices
