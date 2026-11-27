import MindFormal.Run.A775KilledProbe.Segment

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! An exogenous history as a chronological product of complete segment transitions.

A history of `m` segments (episodes, gaps, the delay) has durations `ℓ b` and boundaries
`boundary ℓ b = ℓ 0 + ⋯ + ℓ (b - 1)`, starting at time zero. Each segment carries the restart's
coupling for the world after its boundary (`ExogenousHistory`); its factor is the state marginal
of the segment kernel (`factor`). Proved: the law of the complete information at every boundary is
the entering law carried by the product of the earlier factors (`history_law`). Each factor is
the history's own complete transition over its segment: it is computed from the coupling for the
world from that boundary on. -/

namespace MindFormal.A775KilledProbe
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
  A769RestartConsumers A764RetentionMonotone
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The boundary before segment `b`: the sum of the earlier durations. -/
def boundary (ℓ : ℕ → ℝ≥0) (b : ℕ) : ℝ≥0 := ∑ k ∈ Finset.range b, ℓ k

@[simp] theorem boundary_zero (ℓ : ℕ → ℝ≥0) : boundary ℓ 0 = 0 := by simp [boundary]

theorem boundary_succ (ℓ : ℕ → ℝ≥0) (b : ℕ) : boundary ℓ (b + 1) = boundary ℓ b + ℓ b :=
  Finset.sum_range_succ _ _

/-- An exogenous history of `m` segments on the experiment `E`: the segments' durations, and for
each segment the restart's well-posed coupling for the world after its boundary, read over the
segment. -/
structure ExogenousHistory (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (u : Program A N) (m : ℕ) where
  duration : ℕ → ℝ≥0
  coupling : ∀ b : Fin m, WellPosed hB E.observed.member
    (afterRespond (n := n) (V := V) (Λ := Λ) u (boundary duration b))
    (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (duration b))

variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {u : Program A N} {m : ℕ}

/-- The history's factor `b`: its complete transition over segment `b` (the identity past the
last segment). -/
def ExogenousHistory.factor (H : ExogenousHistory E u m) (b : ℕ) :
    Kernel (Info A N n V Λ) (Info A N n V Λ) :=
  if h : b < m then stateKernel (segment (H.coupling ⟨b, h⟩)) else Kernel.id

instance ExogenousHistory.factor_markov (H : ExogenousHistory E u m) (b : ℕ) :
    IsMarkovKernel (H.factor b) := by
  unfold ExogenousHistory.factor
  split_ifs <;> infer_instance

/-- The history's last boundary: the end of its final segment. -/
def ExogenousHistory.last (H : ExogenousHistory E u m) : ℝ≥0 := boundary H.duration m

/-- The entering law: the law of the complete information at time zero. -/
def entering₀ (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) :
    Measure (Info A N n V Λ) :=
  μ.map (info E.observed 0)

instance entering₀_probability :
    IsProbabilityMeasure (entering₀ E) := by
  unfold entering₀
  exact (Measure.isProbabilityMeasure_map_iff (info_measurable _ _).aemeasurable).mpr inferInstance

/-- **The history product on laws.** The law of the complete information at every boundary is
the entering law carried by the product of the earlier factors. -/
theorem history_law (floor : A674GeneralNoise.FloorOnly E) (hu : Exogenous E u)
    (H : ExogenousHistory E u m) {b : ℕ} (hb : b ≤ m) :
    μ.map (info E.observed (boundary H.duration b)) = pushUpTo H.factor b (entering₀ E) := by
  induction b with
  | zero => simp [entering₀]
  | succ b ih =>
    have hbm : b < m := hb
    rw [boundary_succ, segment_step floor hu _ _ (H.coupling ⟨b, hbm⟩), ih hbm.le,
      pushUpTo_succ]
    simp only [ExogenousHistory.factor, hbm, dite_true]

end
end MindFormal.A775KilledProbe
