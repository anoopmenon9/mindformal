import MindFormal.Run.GivenCompleteHistory.Native
import MindFormal.Tools.GivenHistoryDynamics.Boundary
set_option linter.style.header false

namespace MindFormal.GivenHistoryDynamics
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

/-- The actual increment keeps both signed normal pushes and the same
original stopped innovation. No coordinate is silently declared unreflected. -/
theorem coordinate_increment : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (H : ℝ≥0),
    H ≤ (E.equations.window k).time ω → ∀ c (s t : ℝ≥0), s ≤ t → t ≤ H →
    E.observed.path a t ω c - E.observed.path a s ω c =
      (∫ z in (s : ℝ)..(t : ℝ), writer E a ω z.toNNReal c) +
      (E.observed.push a t ω c - E.observed.push a s ω c) +
      (innovation E k a c ω t - innovation E k a c ω s) := by
  filter_upwards [coordinate_dynamics E] with ω he k a H hH c s t hst htH
  have hi := (he k a H hH c).1
  have hi0 (u : ℝ≥0) (hu : u ≤ H) :
      IntervalIntegrable (fun z : ℝ ↦ writer E a ω z.toNNReal c) volume 0 u :=
    hi.mono_set (by
      rw [uIcc_of_le u.coe_nonneg, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl hu)
  have hit : IntervalIntegrable (fun z : ℝ ↦ writer E a ω z.toNNReal c) volume s t :=
    hi.mono_set (by
      rw [uIcc_of_le (show (s : ℝ) ≤ t from hst), uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc s.coe_nonneg htH)
  have hs := (he k a H hH c).2 s (hst.trans htH)
  have ht := (he k a H hH c).2 t htH
  have split := intervalIntegral.integral_add_adjacent_intervals (hi0 s (hst.trans htH)) hit
  rw [ht, hs, ← split]
  ring

/-- A negative systematic drift yields a decrease only after retaining the
normal-push increment. This is the correction required by the old EW18
integrated companion; a positive activity margin alone does not flatten
an additional positive floor or a relation floor. -/
theorem decrease_with_push : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (H : ℝ≥0),
    H ≤ (E.equations.window k).time ω → ∀ c (s t : ℝ≥0), s ≤ t → t ≤ H →
    ∀ δ b : ℝ,
    (∀ z ∈ Icc (s : ℝ) t, writer E a ω z.toNNReal c ≤ -δ) →
    |innovation E k a c ω s| ≤ b → |innovation E k a c ω t| ≤ b →
    δ*((t : ℝ)-s)-2*b ≤ E.observed.path a s ω c - E.observed.path a t ω c +
      (E.observed.push a t ω c - E.observed.push a s ω c) := by
  filter_upwards [coordinate_dynamics E, coordinate_increment E]
    with ω he hinc k a H hH c s t hst htH δ b hd hs ht
  have hi := (he k a H hH c).1.mono_set (by
    rw [uIcc_of_le (show (s : ℝ) ≤ t from hst), uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc s.coe_nonneg htH)
  have bound := intervalIntegral.integral_mono_on
    (show (s : ℝ) ≤ t from hst) hi (intervalIntegrable_const (c := -δ)) hd
  simp only [intervalIntegral.integral_const, smul_eq_mul] at bound
  have eqn := hinc k a H hH c s t hst htH
  have hs' := (abs_le.mp hs).1
  have ht' := (abs_le.mp ht).2
  nlinarith

/-- The complete elementwise III forcing; every other content, delivery,
presence derivative, horizon and value remains inside the actual integral. -/
def valueForcing (a : A) (ω : Ω) (i : Fin (N a)) (b : Fin (n a))
    (v : V a) (t : ℝ≥0) : ℝ :=
  let d := (E.observed.member a).drift
  let u := E.observed.input t ω a
  let s := E.observed.path a t ω
  d.η b * (d.presence (mindTrace s i) * assembledPresenceRate d s i -
      d.presence (mindTrace s i)^2 / d.τ v) * mindValue s i b v +
    d.η b * d.presence (mindTrace s i) * (d.reward u b +
      ∑ j ∈ Finset.univ.erase i,
        (assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ v) * mindValue s j b v)

theorem value_writer (a : A) (ω : Ω) (t : ℝ≥0) (i : Fin (N a))
    (b : Fin (n a)) (v : V a)
    (identity : ∀ δ, (E.observed.member a).drift.response δ = δ) :
    writer E a ω t (.inr (.inr (.inl (i,b,v)))) = valueForcing E a ω i b v t := by
  let d := (E.observed.member a).drift
  let s := E.observed.path a t ω
  have hs : (∑ j, (assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ v) *
      mindValue s j b v) =
      (assembledPresenceRate d s i-d.presence (mindTrace s i)/d.τ v)*mindValue s i b v +
        ∑ j ∈ Finset.univ.erase i,
          (assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ v)*mindValue s j b v :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  simp only [writer, assembledDrift, Sum.elim_inr, Sum.elim_inl, identity,
    assembledResidual, valueForcing]
  change _ = _
  dsimp only [d, s] at hs
  rw [hs]
  ring

/-- Corrected EW10 on the literal complete original history. The identity
response is its printed shape condition. Lower and upper III regulators
are derived from E.normal.net, and are not absorbed into the innovation. -/
theorem value_equation : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (H : ℝ≥0),
    H ≤ (E.equations.window k).time ω → ∀ i b v,
    (∀ δ, (E.observed.member a).drift.response δ = δ) → ∀ t : ℝ≥0, t ≤ H →
    mindValue (E.observed.path a t ω) i b v =
      mindValue (E.observed.path a 0 ω) i b v +
        (∫ z in (0 : ℝ)..(t : ℝ), valueForcing E a ω i b v z.toNNReal) +
      (E.normal.lower a t ω (.inr (.inr (.inl (i,b,v)))) -
        E.normal.upper a t ω (.inr (.inr (.inl (i,b,v))))) +
      innovation E k a (.inr (.inr (.inl (i,b,v)))) ω t := by
  filter_upwards [coordinate_dynamics E, E.normal.net] with ω he hn k a H hH i b v hi t ht
  have h := (he k a H hH (.inr (.inr (.inl (i,b,v))))).2 t ht
  have hw : (fun z : ℝ ↦ writer E a ω z.toNNReal (.inr (.inr (.inl (i,b,v))))) =
      fun z ↦ valueForcing E a ω i b v z.toNNReal :=
    funext fun z ↦ value_writer E a ω z.toNNReal i b v hi
  rw [hw, hn a t] at h
  exact h

/-- Exact residual of the old .14/.15 companions: their omitted-push
equation is equivalent to equality of the actual lower and upper pushes.
That equality is not a printed hypothesis of the universal EW10 branch. -/
theorem unreflected_value_iff : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (H : ℝ≥0),
    H ≤ (E.equations.window k).time ω → ∀ i b v,
    (∀ δ, (E.observed.member a).drift.response δ = δ) → ∀ t : ℝ≥0, t ≤ H →
    (mindValue (E.observed.path a t ω) i b v =
      mindValue (E.observed.path a 0 ω) i b v +
        (∫ z in (0 : ℝ)..(t : ℝ), valueForcing E a ω i b v z.toNNReal) +
      innovation E k a (.inr (.inr (.inl (i,b,v)))) ω t ↔
      E.normal.lower a t ω (.inr (.inr (.inl (i,b,v)))) =
        E.normal.upper a t ω (.inr (.inr (.inl (i,b,v))))) := by
  filter_upwards [value_equation E] with ω he k a H hH i b v hi t ht
  have eqn := he k a H hH i b v hi t ht
  rw [omitted_push_iff eqn, sub_eq_zero]

end
end MindFormal.GivenHistoryDynamics
