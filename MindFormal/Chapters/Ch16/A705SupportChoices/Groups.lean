import MindFormal.Run.A705SupportChoices.Seat
import MindFormal.Run.A617Choice.Memory
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16 (supporting, ORDER L708): native support certificates for a group.
Every mind of a supplied admitted complete encounter keeps its own pool, bar,
both II writers, every III kind and horizon, gain, focus and native clocks; the
other minds' acts reach it only as received input (the box's envelope). On one
event whose failure is the sum of the minds' DW4.2 bills, box-wide enclosures of
each mind's own target give maintenance, resistance and recruitment, and DW4.7's
race margins give each mind's native act. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair A617Choice
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {H : ℝ≥0}

/-- A box-wide lower enclosure of mind `a`'s own target for content `i`. -/
def LowerSupport (D : Box E a H) (i : Fin (N a)) (c : ℝ) : Prop :=
  ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 D.X D.Xr D.W D.v s →
    ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ D.inputs → (∀ j, q j ∈ ({0, 1} : Set ℝ)) →
    c ≤ normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g
      (assembledInputs (E.observed.member a).drift u q s) i

/-- A box-wide upper enclosure of mind `a`'s own target for content `i`. -/
def UpperSupport (D : Box E a H) (i : Fin (N a)) (c : ℝ) : Prop :=
  ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 D.X D.Xr D.W D.v s →
    ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ D.inputs → (∀ j, q j ∈ ({0, 1} : Set ℝ)) →
    normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g
      (assembledInputs (E.observed.member a).drift u q s) i ≤ c

/-- 19.16.4, FM1.1--FM1.2; ORDER L708. FM1.1: with `ϑ = g + x^need < 1`, a target
exceeds its requirement exactly when the signed surplus `(1-ϑ)ψ(I_b) - ϑℋ_b` is
positive, every other port of that mind's own pool kept in `ℋ_b`. On one event of
probability at least `1 - min(1, Σ_a bill_a)`, for every mind and content: the
actual activity lies above `c + (x(0)-c)e^{-νt} - 2b` while its actual target
stays above `c`, and below `c + (x(0)-c)e^{-νt} + 2b` while it stays below `c`
(variation of constants with continuing writers, traces and reflection); and
FM1.2: with a box-wide lower target enclosure `T_low > x^need + 2b` (every
relation, value, trace and activity face, every input and focus mode) a mind
starting below `T_low` crosses its requirement by
`ν⁻¹log((T_low-x(0))/(T_low-x^need-2b))`, and with an upper enclosure
`T_up < x^need - 2b` it falls below by `ν⁻¹log((x(0)-T_up)/(x^need-2b-T_up))`. -/
@[clause "19.16" 4]
theorem result_19_16_4_L708 (D : (a : A) → Box E a H)
    (cap : (a : A) → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hcap : ∀ a c, 0 ≤ cap a c)
    (hbracket : ∀ a, ∀ ω ∈ (D a).received ∩ (D a).prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H (D a).parameters.stop ω ≤
        ENNReal.ofReal (cap a c)) :
    (∀ (C : Type*) [Fintype C] (σ g need : ℝ) (z : C → ℝ), (∀ j, 0 ≤ z j) → 0 < σ → 0 < need →
      ∀ b, need < normalizedTarget σ g z b ↔
        0 < surplus (g + need) (z b) (σ + ∑ d ∈ Finset.univ.erase b, z d)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ a, (D a).bill (cap a)) ≤ μ.real good ∧ ∀ ω ∈ good, ∀ a (i : Fin (N a)),
        (∀ t ∈ Icc 0 (H : ℝ), ∀ c, (∀ s ∈ Icc 0 t, c ≤ actualTarget E a ω i s) →
          c + (mindActivity (E.observed.path a 0 ω) i - c) *
              Real.exp (-(E.observed.member a).activity.ν * t) -
            2 * (D a).allowance (.inr (.inl i)) ≤ mindActivity (E.observed.path a t.toNNReal ω) i) ∧
        (∀ t ∈ Icc 0 (H : ℝ), ∀ c, (∀ s ∈ Icc 0 t, actualTarget E a ω i s ≤ c) →
          mindActivity (E.observed.path a t.toNNReal ω) i ≤
            c + (mindActivity (E.observed.path a 0 ω) i - c) *
              Real.exp (-(E.observed.member a).activity.ν * t) +
            2 * (D a).allowance (.inr (.inl i))) ∧
        (∀ low need, LowerSupport (D a) i low →
          need + 2 * (D a).allowance (.inr (.inl i)) < low →
          mindActivity (E.observed.path a 0 ω) i < low →
          ∀ t ∈ Icc 0 (H : ℝ),
            Real.log ((low - mindActivity (E.observed.path a 0 ω) i) /
              (low - need - 2 * (D a).allowance (.inr (.inl i)))) /
                (E.observed.member a).activity.ν ≤ t →
            need ≤ mindActivity (E.observed.path a t.toNNReal ω) i) ∧
        (∀ up need, UpperSupport (D a) i up →
          up < need - 2 * (D a).allowance (.inr (.inl i)) →
          up < mindActivity (E.observed.path a 0 ω) i →
          ∀ t ∈ Icc 0 (H : ℝ),
            Real.log ((mindActivity (E.observed.path a 0 ω) i - up) /
              (need - 2 * (D a).allowance (.inr (.inl i)) - up)) /
                (E.observed.member a).activity.ν ≤ t →
            mindActivity (E.observed.path a t.toNNReal ω) i ≤ need) := by
  refine ⟨fun C _ σ g need z hz hσ hn b ↦ surplus_iff z hz hσ hn b, ?_⟩
  obtain ⟨good, hm, hp, he⟩ := group_closed D cap hcap hbracket
  refine ⟨good, hm, hp, fun ω hω a i ↦ ⟨fun t ht c hc ↦ Box.activity_lower (he ω hω a) ht i hc,
    fun t ht c hc ↦ Box.activity_upper (he ω hω a) ht i hc, ?_, ?_⟩⟩
  · intro low need hs hgap hx0 t ht hlong
    exact Box.recruit (he ω hω a) ht i
      (fun s hs' ↦ Box.target_lower (he ω hω a) hs ⟨hs'.1, hs'.2.trans ht.2⟩) hgap hx0 hlong
  · intro up need hs hgap hx0 t ht hlong
    exact Box.release (he ω hω a) ht i
      (fun s hs' ↦ Box.target_upper (he ω hω a) hs ⟨hs'.1, hs'.2.trans ht.2⟩) hgap hx0 hlong

/-- 19.16.1; ORDER L708. Mutually returned acts sustain a learned group assumption.
Every mind's alternative content `alt a` enters at least `x^need + 2b`; the partners'
returned acts, within each mind's received envelope, keep its own target for that
content above a lower enclosure at least `x^need + 2b` over the box (its full pool,
all writers and focus modes); and each mind's DW4.7 race margins name the act
implementing the alternative. Then on one event of probability at least
`1 - min(1, Σ_a bill_a)`, through `H` every mind's alternative stays above its
requirement and every mind's native act in its slot is that act, the act the
world returns to the others. -/
@[clause "19.16" 1]
theorem result_19_16_1_L708 (D : (a : A) → Box E a H) (S : (a : A) → Supports (D a))
    (P : (a : A) → Scores (S a)) (R : (a : A) → RaceCert (P a))
    (cap : (a : A) → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hcap : ∀ a c, 0 ≤ cap a c)
    (hbracket : ∀ a, ∀ ω ∈ (D a).received ∩ (D a).prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H (D a).parameters.stop ω ≤
        ENNReal.ofReal (cap a c))
    (alt : (a : A) → Fin (N a)) (need low : A → ℝ)
    (support : ∀ a, LowerSupport (D a) (alt a) (low a))
    (margin : ∀ a, need a + 2 * (D a).allowance (.inr (.inl (alt a))) ≤ low a)
    (seeded : ∀ a, ∀ ω ∈ (D a).prepared,
      need a + 2 * (D a).allowance (.inr (.inl (alt a))) ≤ mindActivity (E.observed.path a 0 ω) (alt a)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ a, (D a).bill (cap a)) ≤ μ.real good ∧ ∀ ω ∈ good, ∀ a,
        (∀ t ∈ Icc 0 (H : ℝ), need a ≤ mindActivity (E.observed.path a t.toNNReal ω) (alt a)) ∧
        ∃ t ∈ Icc 0 (H : ℝ), (E.observed.records H ω a false).val.val (R a).slot = (t, Sum.inl (R a).w) := by
  obtain ⟨good, hm, hp, he⟩ := group_closed D cap hcap hbracket
  refine ⟨good, hm, hp, fun ω hω a ↦ ⟨fun t ht ↦ ?_, (R a).act (he ω hω a)⟩⟩
  exact Box.maintain (he ω hω a) ht (alt a)
    (fun s hs ↦ Box.target_lower (he ω hω a) (support a) ⟨hs.1, hs.2.trans ht.2⟩) (margin a)
    (seeded a ω (he ω hω a).stream.2)

/-- 19.16.2; ORDER L708. The specified complete group comparison resists one
dissenter `d`: for every other mind, with the dissenter's act inside its received
envelope (its changed pool and returned stream), a lower enclosure of its old
content's target at least `x^need_old + 2b` and an upper enclosure of the
alternative's target at most `x^need_alt - 2b`, entering on the same sides; and
race margins naming its old act. Then on one event of probability at least
`1 - min(1, Σ_a bill_a)`, through `H` every other mind keeps its old content above
and the alternative below their requirements, and acts the old act. -/
@[clause "19.16" 2]
theorem result_19_16_2_L708 (D : (a : A) → Box E a H) (S : (a : A) → Supports (D a))
    (P : (a : A) → Scores (S a)) (R : (a : A) → RaceCert (P a))
    (cap : (a : A) → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hcap : ∀ a c, 0 ≤ cap a c)
    (hbracket : ∀ a, ∀ ω ∈ (D a).received ∩ (D a).prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H (D a).parameters.stop ω ≤
        ENNReal.ofReal (cap a c))
    (dissenter : A) (old alt : (a : A) → Fin (N a)) (needOld needAlt low up : A → ℝ)
    (oldSupport : ∀ a, a ≠ dissenter → LowerSupport (D a) (old a) (low a))
    (altSupport : ∀ a, a ≠ dissenter → UpperSupport (D a) (alt a) (up a))
    (oldMargin : ∀ a, needOld a + 2 * (D a).allowance (.inr (.inl (old a))) ≤ low a)
    (altMargin : ∀ a, up a ≤ needAlt a - 2 * (D a).allowance (.inr (.inl (alt a))))
    (oldStart : ∀ a, ∀ ω ∈ (D a).prepared, needOld a + 2 * (D a).allowance (.inr (.inl (old a))) ≤
      mindActivity (E.observed.path a 0 ω) (old a))
    (altStart : ∀ a, ∀ ω ∈ (D a).prepared, mindActivity (E.observed.path a 0 ω) (alt a) ≤
      needAlt a - 2 * (D a).allowance (.inr (.inl (alt a)))) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ a, (D a).bill (cap a)) ≤ μ.real good ∧ ∀ ω ∈ good, ∀ a, a ≠ dissenter →
        (∀ t ∈ Icc 0 (H : ℝ), needOld a ≤ mindActivity (E.observed.path a t.toNNReal ω) (old a) ∧
          mindActivity (E.observed.path a t.toNNReal ω) (alt a) ≤ needAlt a) ∧
        ∃ t ∈ Icc 0 (H : ℝ), (E.observed.records H ω a false).val.val (R a).slot = (t, Sum.inl (R a).w) := by
  obtain ⟨good, hm, hp, he⟩ := group_closed D cap hcap hbracket
  refine ⟨good, hm, hp, fun ω hω a ha ↦ ⟨fun t ht ↦ ⟨?_, ?_⟩, (R a).act (he ω hω a)⟩⟩
  · exact Box.maintain (he ω hω a) ht (old a)
      (fun s hs ↦ Box.target_lower (he ω hω a) (oldSupport a ha) ⟨hs.1, hs.2.trans ht.2⟩)
      (oldMargin a) (oldStart a ω (he ω hω a).stream.2)
  · exact Box.hold_below (he ω hω a) ht (alt a)
      (fun s hs ↦ Box.target_upper (he ω hω a) (altSupport a ha) ⟨hs.1, hs.2.trans ht.2⟩)
      (altMargin a) (altStart a ω (he ω hω a).stream.2)

/-- 19.16.3; ORDER L708. A sufficiently sustained joint change recruits the
remaining minds. With the changed group `G` acting the alternative, each remaining
mind's received envelope keeps its own target for the alternative above
`T_low > x^need + 2b` over the box; if the returned support lasts
`H ≥ ν⁻¹log((T_low-x(0))/(T_low-x^need-2b))` for every remaining mind, then on one
event of probability at least `1 - min(1, Σ_a bill_a)` every remaining mind's
alternative has crossed its requirement by `H`, every changed mind keeps its own
above (its seed margin), and each mind's native act is the one its race margins
name. -/
@[clause "19.16" 3]
theorem result_19_16_3_L708 (D : (a : A) → Box E a H) (S : (a : A) → Supports (D a))
    (P : (a : A) → Scores (S a)) (R : (a : A) → RaceCert (P a))
    (cap : (a : A) → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hcap : ∀ a c, 0 ≤ cap a c)
    (hbracket : ∀ a, ∀ ω ∈ (D a).received ∩ (D a).prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H (D a).parameters.stop ω ≤
        ENNReal.ofReal (cap a c))
    (G : Finset A) (alt : (a : A) → Fin (N a)) (need low : A → ℝ)
    (support : ∀ a, LowerSupport (D a) (alt a) (low a))
    (margin : ∀ a, need a + 2 * (D a).allowance (.inr (.inl (alt a))) < low a)
    (below : ∀ a, a ∉ G → ∀ ω ∈ (D a).prepared, mindActivity (E.observed.path a 0 ω) (alt a) < low a)
    (lasting : ∀ a, a ∉ G → ∀ ω ∈ (D a).prepared,
      Real.log ((low a - mindActivity (E.observed.path a 0 ω) (alt a)) /
        (low a - need a - 2 * (D a).allowance (.inr (.inl (alt a))))) /
          (E.observed.member a).activity.ν ≤ H)
    (seeded : ∀ a ∈ G, ∀ ω ∈ (D a).prepared,
      need a + 2 * (D a).allowance (.inr (.inl (alt a))) ≤ mindActivity (E.observed.path a 0 ω) (alt a)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ a, (D a).bill (cap a)) ≤ μ.real good ∧ ∀ ω ∈ good,
        (∀ a, a ∉ G → need a ≤ mindActivity (E.observed.path a H ω) (alt a)) ∧
        (∀ a ∈ G, ∀ t ∈ Icc 0 (H : ℝ), need a ≤ mindActivity (E.observed.path a t.toNNReal ω) (alt a)) ∧
        ∀ a, ∃ t ∈ Icc 0 (H : ℝ),
          (E.observed.records H ω a false).val.val (R a).slot = (t, Sum.inl (R a).w) := by
  obtain ⟨good, hm, hp, he⟩ := group_closed D cap hcap hbracket
  refine ⟨good, hm, hp, fun ω hω ↦ ⟨fun a ha ↦ ?_, fun a ha t ht ↦ ?_,
    fun a ↦ (R a).act (he ω hω a)⟩⟩
  · have hH : (H : ℝ) ∈ Icc 0 (H : ℝ) := ⟨H.coe_nonneg, le_rfl⟩
    have h := Box.recruit (he ω hω a) hH (alt a)
      (fun s hs ↦ Box.target_lower (he ω hω a) (support a) ⟨hs.1, hs.2⟩) (margin a)
      (below a ha ω (he ω hω a).stream.2) (lasting a ha ω (he ω hω a).stream.2)
    simpa only [Real.toNNReal_coe] using h
  · exact Box.maintain (he ω hω a) ht (alt a)
      (fun s hs ↦ Box.target_lower (he ω hω a) (support a) ⟨hs.1, hs.2.trans ht.2⟩)
      (margin a).le (seeded a ha ω (he ω hω a).stream.2)

/-- The retained trace never falls faster than its own decay. -/
theorem expConv_persist {lam r0 t1 t : ℝ} {x : ℝ → ℝ} (hl : 0 < lam)
    (h1 : t1 ≤ t) (hx : Continuous x) (hxn : ∀ s, 0 ≤ x s) :
    Real.exp (-lam * (t - t1)) * expConv lam r0 x t1 ≤ expConv lam r0 x t := by
  have key (u : ℝ) : expConv lam r0 x u = Real.exp (-lam * u) *
      (r0 + lam * ∫ s in (0 : ℝ)..u, Real.exp (lam * s) * x s) := by
    rw [expConv_eq]
    have : (∫ s in (0 : ℝ)..u, Real.exp (-lam * (u - s)) * x s) =
        Real.exp (-lam * u) * ∫ s in (0 : ℝ)..u, Real.exp (lam * s) * x s := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext s
      rw [← mul_assoc, ← Real.exp_add]; ring_nf
    rw [this]; ring
  have hint (u v : ℝ) : IntervalIntegrable (fun s ↦ Real.exp (lam * s) * x s) volume u v :=
    (by fun_prop : Continuous fun s ↦ Real.exp (lam * s) * x s).intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 t1) (hint t1 t)
  have hnn : 0 ≤ ∫ s in t1..t, Real.exp (lam * s) * x s :=
    intervalIntegral.integral_nonneg h1 fun s _ ↦ mul_nonneg (Real.exp_pos _).le (hxn s)
  rw [key, key, ← mul_assoc, ← Real.exp_add]
  have he : -lam * (t - t1) + -lam * t1 = -lam * t := by ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← hsplit]
  nlinarith

/-- 19.16.10; ORDER L708. Effective overlap is overlap of received support and may
outlast the initiating acts. On every admitted complete encounter, almost surely
every mind's D4 trace of every content (the carrier of received presence) stays
at least `e^{-λ(t-t₁)} r(t₁)` after any time `t₁`, whether or not anything is
received after `t₁`; and FM1.2's recruitment needs only that the received-support
enclosure of the target last, not that the initiating acts continue. -/
@[clause "19.16" 10]
theorem result_19_16_10_L708
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (D : (a : A) → Box E a H)
    (cap : (a : A) → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hcap : ∀ a c, 0 ≤ cap a c)
    (hbracket : ∀ a, ∀ ω ∈ (D a).received ∩ (D a).prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H (D a).parameters.stop ω ≤
        ENNReal.ofReal (cap a c)) :
    (∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (l : Λ a) (t1 t : ℝ≥0), t1 ≤ t →
      Real.exp (-(E.observed.member a).rate l * ((t : ℝ) - t1)) *
          mindTrace (E.observed.path a t1 ω) i l ≤ mindTrace (E.observed.path a t ω) i l) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ a, (D a).bill (cap a)) ≤ μ.real good ∧ ∀ ω ∈ good, ∀ a (i : Fin (N a)),
        ∀ low need, LowerSupport (D a) i low →
          need + 2 * (D a).allowance (.inr (.inl i)) < low →
          mindActivity (E.observed.path a 0 ω) i < low →
          Real.log ((low - mindActivity (E.observed.path a 0 ω) i) /
              (low - need - 2 * (D a).allowance (.inr (.inl i)))) /
            (E.observed.member a).activity.ν ≤ H →
          need ≤ mindActivity (E.observed.path a H ω) i := by
  refine ⟨?_, ?_⟩
  · filter_upwards [native_trace_solution E, E.observed.physical] with ω hω hphys a i l t1 t ht
    rw [hω a i l t1, hω a i l t]
    exact expConv_persist ((E.admitted a).rate_positive l) ht
      (activityPath_continuous E a i ω) (fun s ↦ (hphys a s.toNNReal).1 i)
  · obtain ⟨good, hm, hp, he⟩ := group_closed D cap hcap hbracket
    refine ⟨good, hm, hp, fun ω hω a i low need hs hgap hx0 hlong ↦ ?_⟩
    have hH : (H : ℝ) ∈ Icc 0 (H : ℝ) := ⟨H.coe_nonneg, le_rfl⟩
    have h := Box.recruit (he ω hω a) hH i
      (fun s hs' ↦ Box.target_lower (he ω hω a) hs hs') hgap hx0 hlong
    simpa only [Real.toNNReal_coe] using h

end
end MindFormal.A705SupportChoices
