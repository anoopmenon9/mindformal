import MindFormal.Run.StatePieces
import MindFormal.Run.FiniteClockFlow
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-!
The primitive-world route in GW1. This receipt program is evaluated on the
original sample space. Its external randomness need not have a finite Brownian
code, be independent of preparations, or be known initially. Its fields contain
neither a native solution nor a record or conditional kernel.

Joint history/progressive measurability is essential: separate measurability
at each fixed history would not justify substituting a stopped random history.
-/

namespace MindFormal.GroupsWorld
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N : A → ℕ}

abbrev ActionHistories (A : Type*) (N : A → ℕ) := FiniteClocks.Histories A N

abbrev GroupInput (A : Type*) (N : A → ℕ) := (a : A) → Fin (N a) → ℝ

/-- A causal receipt mechanism with arbitrary original external randomness.
All bounds concern prescribed histories on one common full-measure event.
Regularity and noise admission of the member minds are separate obligations. -/
structure PrimitiveWorld (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (sensed : (a : A) → Finset (Fin (N a))) where
  emit : ℝ≥0 → ((a : A) → FiniteActionHistory (Fin (N a))) → Ω → GroupInput A N
  joint : Measurable (fun p : ℝ≥0 × (ActionHistories A N × Ω) ↦
    emit p.1 (fun a ↦ actionPast p.1 (p.2.1 a).val) p.2.2)
  progressive : ∀ t : ℝ≥0,
    Measurable[(inferInstance : MeasurableSpace (Iic t)).prod
      ((inferInstance : MeasurableSpace (ActionHistories A N)).prod (ℱ t))]
      (fun p : Iic t × (ActionHistories A N × Ω) ↦
        emit p.1 (fun a ↦ actionPast p.1 (p.2.1 a).val) p.2.2)
  common_bound : ∀ᵐ ω ∂μ, ∀ h : ActionHistories A N, ∀ H : ℝ≥0,
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t ≤ H,
      ‖emit t (fun a ↦ actionPast t (h a).val) ω‖ ≤ U
  nonnegative : ∀ t (h : ActionHistories A N) ω,
    0 ≤ emit t (fun a ↦ actionPast t (h a).val) ω
  off_sensed : ∀ t (h : ActionHistories A N) ω a i, i ∉ sensed a →
    emit t (fun b ↦ actionPast t (h b).val) ω a i = 0

variable {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {sensed : (a : A) → Finset (Fin (N a))}

/-- Read only actual strictly earlier action marks. -/
def PrimitiveWorld.read (W : PrimitiveWorld μ ℱ sensed)
    (t : ℝ≥0) (h : ActionHistories A N) (ω : Ω) : GroupInput A N :=
  W.emit t (fun a ↦ actionPast t (h a).val) ω

/-- The interval through the entry remains the preceding piece's responsibility.
The value after entry uses the history known at that entry. -/
def PrimitiveWorld.after (W : PrimitiveWorld μ ℱ sensed)
    (θ : Ω → WithTop ℝ≥0) (h : Ω → ActionHistories A N)
    (t : ℝ≥0) (ω : Ω) : GroupInput A N :=
  if θ ω < (t : WithTop ℝ≥0) then W.read t (h ω) ω else 0

/-- GW1 §2: joint progressive evaluation remains progressive after substitution
of a stopped known history. No independence or deterministic bound over all
histories is used. `KnownAt` is a measurability condition on the history. -/
theorem PrimitiveWorld.after_progressive (W : PrimitiveWorld μ ℱ sensed)
    {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime ℱ θ)
    {h : Ω → ActionHistories A N} (empty : ActionHistories A N)
    (hh : KnownAt ℱ θ empty h) : Progressive ℱ (W.after θ h) := by
  let read : ℝ≥0 → ActionHistories A N → Ω → GroupInput A N := W.read
  let output : ℝ≥0 → Ω → GroupInput A N := W.after θ h
  change Progressive ℱ output
  intro t
  have hset := measurableSet_after hθ t
  have hprog := W.progressive t
  let : MeasurableSpace Ω := ℱ t
  let h' : Ω → ActionHistories A N := fun ω ↦ if θ ω ≤ t then h ω else empty
  have hh' : Measurable h' := hh t
  have hread : Measurable (fun p : Iic t × Ω ↦ read p.1 (h' p.2) p.2) :=
    hprog.comp (measurable_fst.prodMk
      ((hh'.comp measurable_snd).prodMk measurable_snd))
  have heq : (fun p : Iic t × Ω ↦ output p.1 p.2) =
      fun p ↦ if θ p.2 < ((p.1 : ℝ≥0) : WithTop ℝ≥0)
        then read p.1 (h' p.2) p.2 else 0 := by
    funext p
    dsimp only [output, read, PrimitiveWorld.after]
    split_ifs with hp
    · have ht : θ p.2 ≤ t := hp.le.trans (WithTop.coe_le_coe.mpr p.1.property)
      simp only [h', ht, ite_true]
    · rfl
  rw [heq]
  exact (Measurable.ite hset hread measurable_const).stronglyMeasurable

/-- The common full-measure bound includes a randomly selected known history.
The bound remains path dependent; no supremum over all histories is taken. -/
theorem PrimitiveWorld.after_locallyBounded (W : PrimitiveWorld μ ℱ sensed)
    (θ : Ω → WithTop ℝ≥0) (h : Ω → ActionHistories A N) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ U : ℝ, ∀ t ≤ H, ‖W.after θ h t ω‖ ≤ U := by
  filter_upwards [W.common_bound] with ω hω H
  obtain ⟨U, hU, hb⟩ := hω (h ω) H
  refine ⟨U, fun t ht ↦ ?_⟩
  unfold PrimitiveWorld.after
  split_ifs
  · exact hb t ht
  · simpa only [norm_zero] using hU

theorem PrimitiveWorld.after_nonnegative (W : PrimitiveWorld μ ℱ sensed)
    (θ : Ω → WithTop ℝ≥0) (h : Ω → ActionHistories A N) (t : ℝ≥0) (ω : Ω) :
    0 ≤ W.after θ h t ω := by
  unfold PrimitiveWorld.after
  split_ifs
  · exact W.nonnegative t (h ω) ω
  · exact le_rfl

theorem PrimitiveWorld.after_off_sensed (W : PrimitiveWorld μ ℱ sensed)
    (θ : Ω → WithTop ℝ≥0) (h : Ω → ActionHistories A N) (t : ℝ≥0) (ω : Ω)
    (a : A) (i : Fin (N a)) (hi : i ∉ sensed a) : W.after θ h t ω a i = 0 := by
  unfold PrimitiveWorld.after
  split_ifs
  · exact W.off_sensed t (h ω) ω a i hi
  · rfl

end
end MindFormal.GroupsWorld
