import MindFormal.Run.CountableContinuationRepair.Event
import MindFormal.Run.GroupsWorld.NativeMargins
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableScopeRepair
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The printed finite-horizon coefficient hypotheses, collected once.
The local inequalities concern the assembled complete writer and original
rows inside a box. No successful event, path tube or record is a field. -/
structure CorridorControl
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) where
  reference : Reference E a H
  radius : ℝ≥0
  allowance : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ
  rowBound : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ
  allowance_pos : ∀ c, 0 < allowance c
  d0 : ℝ
  L : ℝ
  mismatch : ℝ
  ε : ℝ
  d0_nonneg : 0 ≤ d0
  L_nonneg : 0 ≤ L
  mismatch_nonneg : 0 ≤ mismatch
  enclosure : Set Ω
  measurable : MeasurableSet enclosure
  mass : 1 - ε ≤ μ.real enclosure
  forcing : Ω → ℝ → ℝ
  forcing_integrable : ∀ ω ∈ enclosure, IntervalIntegrable (forcing ω) volume 0 H
  forcing_budget : ∀ ω ∈ enclosure, ∀ t : HorizonTime H,
    (∫ s in (0 : ℝ)..(t : ℝ), forcing ω s) ≤ mismatch
  start : ∀ ω ∈ enclosure, ‖E.observed.path a 0 ω - reference.path ω 0‖ ≤ d0
  writer : ∀ ω ∈ enclosure, ∀ t : HorizonTime H,
    ‖reference.displacement ⟨t, t.property.1⟩ ω‖ ≤ radius →
    ‖nativeWriter E a ω t - reference.writer ω t‖ ≤
      L * ‖reference.displacement ⟨t, t.property.1⟩ ω‖ + forcing ω t
  row : ∀ ω ∈ enclosure, ∀ t ∈ Ioc 0 H,
    ‖reference.displacement t ω‖ ≤ radius → ∀ c,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (rowBound c ^ 2)
  close : corridorError H d0 ‖allowance‖ L mismatch < radius

namespace CorridorControl
variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} (C : CorridorControl E a H)

def error : ℝ := corridorError H C.d0 ‖C.allowance‖ C.L C.mismatch

def failure : ℝ := min 1 (C.ε + ∑ c, rowPrice (C.allowance c) (C.rowBound c ^ 2 * (H : ℝ)))

structure Tube (ω : Ω) : Prop where
  exit : (H : WithTop ℝ≥0) < exitTime C.reference.displacement C.radius ω
  norm : ∀ t ≤ H, ‖E.observed.path a t ω - C.reference.path ω t‖ ≤ C.error
  coordinate : ∀ t ≤ H, ∀ c,
    |E.observed.path a t ω c - C.reference.path ω t c| ≤ C.error

theorem certificate [Countable J] : ∃ good : Set Ω, MeasurableSet good ∧
    good ⊆ C.enclosure ∧ 1 - C.failure ≤ μ.real good ∧ ∀ ω ∈ good, C.Tube ω := by
  obtain ⟨good, hm, he, hp, hg⟩ := corridor_event E a H C.reference C.radius
    C.allowance C.rowBound C.allowance_pos C.d0_nonneg C.L_nonneg C.mismatch_nonneg
    C.enclosure C.measurable C.mass C.forcing C.forcing_integrable C.forcing_budget
    C.start C.writer C.row C.close
  exact ⟨good, hm, he, hp, fun ω hω ↦ ⟨(hg ω hω).1,
    fun t ht ↦ (hg ω hω).2 t ht |>.1, fun t ht ↦ (hg ω hω).2 t ht |>.2⟩⟩

variable {C} {ω : Ω}

theorem Tube.read (h : C.Tube ω) (f : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    {t : ℝ≥0} (ht : t ≤ H) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s, ‖s - C.reference.path ω t‖ ≤ C.radius →
      |f s - f (C.reference.path ω t)| ≤ L * ‖s - C.reference.path ω t‖) :
    |f (E.observed.path a t ω) - f (C.reference.path ω t)| ≤ L * C.error :=
  (hf _ ((h.norm t ht).trans C.close.le)).trans (mul_le_mul_of_nonneg_left (h.norm t ht) hL)

/-- All activity margin consequences of CC1.9 hold on this same native
sample, without a record-success hypothesis or an independence premise. -/
structure Protected (C : CorridorControl E a H) (ω : Ω) (α : ℝ) : Prop where
  arrival : ∀ i t, t ≤ H → α + C.error < mindActivity (C.reference.path ω t) i →
    α < mindActivity (E.observed.path a t ω) i
  nonarrival : ∀ i,
    (∀ t ≤ H, mindActivity (C.reference.path ω t) i < α - C.error) →
    ∀ t ≤ H, mindActivity (E.observed.path a t ω) i < α
  first : ∀ i t, t ≤ H → α + C.error < mindActivity (C.reference.path ω t) i →
    (∀ j, j ≠ i → ∀ s ≤ t, mindActivity (C.reference.path ω s) j < α - C.error) →
    α < mindActivity (E.observed.path a t ω) i ∧
      ∀ j, j ≠ i → ∀ s ≤ t, mindActivity (E.observed.path a s ω) j < α
  joint : ∀ i j (l u : ℝ≥0), u ≤ H →
    (∀ t ∈ Icc l u, α + C.error < mindActivity (C.reference.path ω t) i ∧
      α + C.error < mindActivity (C.reference.path ω t) j) →
    ∀ t ∈ Icc l u, α < mindActivity (E.observed.path a t ω) i ∧
      α < mindActivity (E.observed.path a t ω) j
  bracket : ∀ i (l u : ℝ≥0), l ≤ u → u ≤ H →
    (∀ t < l, mindActivity (C.reference.path ω t) i < α - C.error) →
    α + C.error < mindActivity (C.reference.path ω u) i →
    (∀ t < l, mindActivity (E.observed.path a t ω) i < α) ∧
      ∃ t ∈ Icc l u, α ≤ mindActivity (E.observed.path a t ω) i

theorem Tube.protected (h : C.Tube ω) (α : ℝ) : C.Protected ω α := by
  have hd (i : Fin (N a)) (t : ℝ≥0) (ht : t ≤ H) :
      |mindActivity (E.observed.path a t ω) i - mindActivity (C.reference.path ω t) i| ≤ C.error :=
    h.coordinate t ht (.inr (.inl i))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i t ht hi
    have := abs_le.mp (hd i t ht)
    linarith
  · intro i hi t ht
    have hh := abs_le.mp (hd i t ht)
    have hr := hi t ht
    linarith
  · intro i t ht hi hr
    constructor
    · have hh := abs_le.mp (hd i t ht)
      linarith [hh.1]
    · intro j hj s hs
      have hh := abs_le.mp (hd j s (hs.trans ht))
      have hb := hr j hj s hs
      linarith [hh.2]
  · intro i j l u hu hr t ht
    have hi := (abs_le.mp (hd i t (ht.2.trans hu))).1
    have hj := (abs_le.mp (hd j t (ht.2.trans hu))).1
    constructor <;> linarith [(hr t ht).1, (hr t ht).2]
  · intro i l u hlu hu hr hb
    constructor
    · intro t ht
      have hh := (abs_le.mp (hd i t (ht.le.trans (hlu.trans hu)))).2
      linarith [hr t ht]
    · refine ⟨u, ⟨hlu, le_rfl⟩, ?_⟩
      have hh := (abs_le.mp (hd i u hu)).1
      linarith

end CorridorControl
end
end MindFormal.CountableContinuationRepair
