import MindFormal.Tools.BrownianOccupation.Basic
import MindFormal.Tools.NativeTimes
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Nat
set_option linter.style.header false

/-! Deterministic facts about the existing native first-crossing recursion.
The guard has one candidate and is the supplied sign path. Missing events
remain `⊤`; they are never replaced by arbitrary finite search times. -/

namespace MindFormal.RefractoryOccupation
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

/-- The existing native event recursion specialized to one sign guard. -/
def event (x : ℝ≥0 → ℝ) (θ : ℝ≥0) (n : ℕ) : WithTop ℝ≥0 :=
  nativeEvent (fun t (_ : Unit) (_ : Unit) ↦ x t) θ n ()

/-- Closed-horizon event indices: the initial event and an event exactly
at the right endpoint are included. An absent event is excluded. -/
def indices (x : ℝ≥0 → ℝ) (θ H : ℝ≥0) : Set ℕ := {n | event x θ n ≤ H}

/-- The actual cardinality of the finite closed-horizon index set. -/
def count (x : ℝ≥0 → ℝ) (θ H : ℝ≥0) : ℕ := (indices x θ H).ncard

private theorem release_le {G : ℝ≥0 → Unit → Unit → ℝ}
    {σ : Unit → WithTop ℝ≥0} (hc : Continuous (fun t ↦ G t () ())) :
    σ () ≤ nativeTime G σ () := by
  generalize he : nativeTime G σ () = e
  induction e using WithTop.recTopCoe with
  | top => exact le_top
  | coe s =>
    obtain ⟨t, hts, hσ, _⟩ := (nativeTime_le_iff (fun _ ↦ hc) s).mp he.le
    exact hσ.trans (WithTop.coe_le_coe.mpr hts)

/-- A later search is released one whole pause after its predecessor. -/
theorem event_add_pause_le {x : ℝ≥0 → ℝ} (hc : Continuous x) (θ : ℝ≥0) (n : ℕ) :
    event x θ n + θ ≤ event x θ (n + 1) :=
  release_le (G := fun t (_ : Unit) (_ : Unit) ↦ x t)
    (σ := fun _ ↦ event x θ n + θ) hc

/-- Successive events cannot run backwards, including after termination. -/
theorem event_monotone {x : ℝ≥0 → ℝ} (hc : Continuous x) (θ : ℝ≥0) :
    Monotone (event x θ) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_trans (le_add_of_nonneg_right (by positivity)) (event_add_pause_le hc θ n)

/-- Positive pauses force an increasing deterministic lower bound on
event times, without assuming that any later event exists. -/
theorem event_lower {x : ℝ≥0 → ℝ} (hc : Continuous x) (θ : ℝ≥0) (n : ℕ) :
    (((n : ℝ≥0) * θ : ℝ≥0) : WithTop ℝ≥0) ≤ event x θ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ((((n + 1 : ℕ) : ℝ≥0) * θ : ℝ≥0) : WithTop ℝ≥0) =
          (((n : ℝ≥0) * θ : ℝ≥0) : WithTop ℝ≥0) + θ := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, WithTop.coe_add]
      _ ≤ event x θ n + θ := add_le_add ih le_rfl
      _ ≤ event x θ (n + 1) := event_add_pause_le hc θ n

/-- Every index counted at a finite horizon is bounded by `⌊H/θ⌋`. -/
theorem index_le_floor {x : ℝ≥0 → ℝ} (hc : Continuous x) {θ : ℝ≥0} (hθ : 0 < θ)
    {H : ℝ≥0} {n : ℕ} (hn : n ∈ indices x θ H) : n ≤ ⌊H / θ⌋₊ := by
  have h : (n : ℝ≥0) * θ ≤ H := WithTop.coe_le_coe.mp ((event_lower hc θ n).trans hn)
  exact Nat.le_floor ((le_div_iff₀ hθ).mpr h)

/-- Local finiteness comes from the pause alone; no recurrence or
existence of infinitely many acts is assumed. -/
theorem indices_finite {x : ℝ≥0 → ℝ} (hc : Continuous x) {θ : ℝ≥0} (hθ : 0 < θ)
    (H : ℝ≥0) : (indices x θ H).Finite :=
  (finite_Iic ⌊H / θ⌋₊).subset (fun _ hn ↦ index_le_floor hc hθ hn)

/-- The closed-horizon count retains the initial-act allowance. -/
theorem count_le {x : ℝ≥0 → ℝ} (hc : Continuous x) {θ : ℝ≥0} (hθ : 0 < θ)
    (H : ℝ≥0) : count x θ H ≤ ⌊H / θ⌋₊ + 1 := by
  have h := ncard_le_ncard (t := Iic ⌊H / θ⌋₊) (fun _ hn ↦ index_le_floor hc hθ hn)
  simpa only [count, ncard_Iic_nat] using h

/-- If the guard is initially eligible, the first native act is exactly
at zero. In particular it is present even when the horizon is zero. -/
theorem event_zero {x : ℝ≥0 → ℝ} (hc : Continuous x) (h0 : 0 ≤ x 0) (θ : ℝ≥0) :
    event x θ 0 = 0 := by
  apply le_antisymm _ bot_le
  change nativeTime (fun t (_ : Unit) (_ : Unit) ↦ x t)
    (fun _ ↦ (0 : WithTop ℝ≥0)) () ≤ (0 : ℝ≥0)
  exact (nativeTime_le_iff (fun _ ↦ hc) 0).mpr ⟨0, le_rfl, le_rfl, (), h0⟩

/-- A finite native event is eligible at its own time. -/
theorem event_contact {x : ℝ≥0 → ℝ} (hc : Continuous x) (θ : ℝ≥0)
    {n : ℕ} {s : ℝ≥0} (he : event x θ n = s) : 0 ≤ x s := by
  let σ : Unit → WithTop ℝ≥0 := fun _ ↦ if n = 0 then 0 else event x θ (n - 1) + θ
  have hrec : event x θ n = nativeTime (fun t (_ : Unit) (_ : Unit) ↦ x t) σ () := by
    cases n <;> simp [event, nativeEvent, σ]
  obtain ⟨t, hts, hσ, _, ht⟩ := (nativeTime_le_iff (fun _ ↦ hc) s).mp (hrec.symm.trans he).le
  have hst : s ≤ t := by
    apply WithTop.coe_le_coe.mp
    rw [← he, hrec]
    exact (nativeTime_le_iff (fun _ ↦ hc) t).mpr ⟨t, le_rfl, hσ, (), ht⟩
  exact le_antisymm hts hst ▸ ht

/-- Distinct finite event times are separated by a full pause. -/
theorem event_separated {x : ℝ≥0 → ℝ} (hc : Continuous x) (θ : ℝ≥0)
    {n m : ℕ} (hnm : n < m) {s t : ℝ≥0}
    (hs : event x θ n = s) (ht : event x θ m = t) : s + θ ≤ t := by
  apply WithTop.coe_le_coe.mp
  rw [WithTop.coe_add, ← hs, ← ht]
  exact (event_add_pause_le hc θ n).trans (event_monotone hc θ (Nat.succ_le_iff.mpr hnm))

/-- Once a search has no future event, all subsequent events are absent. -/
theorem event_eq_top_of_eq_top {x : ℝ≥0 → ℝ} (hc : Continuous x) (θ : ℝ≥0)
    {n m : ℕ} (hnm : n ≤ m) (hn : event x θ n = ⊤) : event x θ m = ⊤ := by
  exact top_le_iff.mp (hn ▸ event_monotone hc θ hnm)

/-- At a nonnegative sign time, some preceding native act still has
its refractory interval covering that time. The right end is open:
an eligible time exactly at release produces the next act. -/
theorem positive_covered {x : ℝ≥0 → ℝ} (hc : Continuous x) (h0 : 0 ≤ x 0)
    {θ : ℝ≥0} (hθ : 0 < θ) {t : ℝ≥0} (ht : 0 ≤ x t) :
    ∃ n : ℕ, ∃ s : ℝ≥0, event x θ n = s ∧ s ≤ t ∧ t < s + θ := by
  have hf := indices_finite hc hθ t
  have hz : (0 : ℕ) ∈ indices x θ t := by
    change event x θ 0 ≤ t
    rw [event_zero hc h0 θ]
    exact bot_le
  obtain ⟨n, hn, hmax⟩ := hf.exists_maximal ⟨0, hz⟩
  have hn' : event x θ n ≤ (t : WithTop ℝ≥0) := hn
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hn')
  have hs := hs.symm
  refine ⟨n, s, hs, WithTop.coe_le_coe.mp (hs ▸ hn), lt_of_not_ge fun hrelease ↦ ?_⟩
  have hnext : n + 1 ∈ indices x θ t := by
    change nativeTime (fun t (_ : Unit) (_ : Unit) ↦ x t)
      (fun _ ↦ event x θ n + θ) () ≤ t
    apply (nativeTime_le_iff (fun _ ↦ hc) t).mpr
    refine ⟨t, le_rfl, ?_, (), ht⟩
    rw [hs, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr hrelease
  have hle : n + 1 ≤ n := hmax hnext (by omega)
  omega

/-- The finite time attached to a closed-horizon native index. -/
def time {x : ℝ≥0 → ℝ} {θ H : ℝ≥0} (n : indices x θ H) : ℝ≥0 :=
  (event x θ n).untop (ne_top_of_le_ne_top WithTop.coe_ne_top n.property)

/-- Extracting a finite event time preserves the original native event. -/
theorem event_time {x : ℝ≥0 → ℝ} {θ H : ℝ≥0} (n : indices x θ H) :
    event x θ n = (time n : WithTop ℝ≥0) := (WithTop.coe_untop _ _).symm

/-- A counted event's extracted time lies in the closed horizon. -/
theorem time_le {x : ℝ≥0 → ℝ} {θ H : ℝ≥0} (n : indices x θ H) : time n ≤ H :=
  WithTop.coe_le_coe.mp ((event_time n) ▸ n.property)

/-- Full refractory intervals of the acts counted by `H`, including
the possible final interval's overhang beyond `H`. -/
def refractory (x : ℝ≥0 → ℝ) (θ H : ℝ≥0) : Set ℝ :=
  ⋃ n : indices x θ H, Ico (time n : ℝ) ((time n : ℝ) + θ)

/-- Refractory coverage is a measurable countable union of half-open
intervals, whether or not local finiteness has yet been established. -/
theorem measurableSet_refractory (x : ℝ≥0 → ℝ) (θ H : ℝ≥0) :
    MeasurableSet (refractory x θ H) := MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

/-- Only one pause's width can overhang the observation horizon. -/
theorem refractory_subset (x : ℝ≥0 → ℝ) (θ H : ℝ≥0) :
    refractory x θ H ⊆ Ico 0 ((H : ℝ) + θ) := by
  rintro t ⟨_, ⟨n, rfl⟩, ht⟩
  exact ⟨(time n).2.trans ht.1, ht.2.trans_le (add_le_add (time_le n) le_rfl)⟩

/-- Full refractory intervals are disjoint. Contact at a release time
belongs to the later act's interval. -/
theorem refractory_disjoint {x : ℝ≥0 → ℝ} (hc : Continuous x) (θ H : ℝ≥0) :
    Pairwise (fun n m : indices x θ H ↦
      Disjoint (Ico (time n : ℝ) ((time n : ℝ) + θ))
        (Ico (time m : ℝ) ((time m : ℝ) + θ))) := by
  intro n m hnm
  have hne : (n : ℕ) ≠ m := fun h ↦ hnm (Subtype.ext h)
  apply disjoint_left.mpr
  intro t hn hm
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := event_separated hc θ h (event_time n) (event_time m)
    have hs' : (time n : ℝ) + θ ≤ time m := hs
    linarith [hn.2, hm.1]
  · have hs := event_separated hc θ h (event_time m) (event_time n)
    have hs' : (time m : ℝ) + θ ≤ time n := hs
    linarith [hm.2, hn.1]

/-- The total length of the full disjoint refractory intervals is the
pause multiplied by the closed-horizon count. -/
theorem refractory_length {x : ℝ≥0 → ℝ} (hc : Continuous x) {θ : ℝ≥0} (hθ : 0 < θ)
    (H : ℝ≥0) : volume.real (refractory x θ H) = (θ : ℝ) * count x θ H := by
  let := (indices_finite hc hθ H).fintype
  rw [refractory, measureReal_iUnion_fintype (refractory_disjoint hc θ H)
    (fun _ ↦ measurableSet_Ico) (fun _ ↦ (measure_Ico_lt_top).ne)]
  simp [Real.volume_real_Ico, count, Set.fintypeCard_eq_ncard, mul_comm]

/-- Every nonnegative sign time in the observation window lies in a
refractory interval of a counted native act. -/
theorem positive_subset_refractory {x : ℝ≥0 → ℝ} (hc : Continuous x) (h0 : 0 ≤ x 0)
    {θ : ℝ≥0} (hθ : 0 < θ) (H : ℝ≥0) :
    Icc 0 (H : ℝ) ∩ {t : ℝ | 0 ≤ x t.toNNReal} ⊆ refractory x θ H := by
  intro t ht
  obtain ⟨n, s, he, hst, hts⟩ := positive_covered hc h0 hθ ht.2
  have htH : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.1.2
  have hn : n ∈ indices x θ H := by
    change event x θ n ≤ H
    rw [he]
    exact WithTop.coe_le_coe.mpr (hst.trans htH)
  let k : indices x θ H := ⟨n, hn⟩
  have heq : time k = s := WithTop.coe_injective ((event_time k).symm.trans he)
  apply mem_iUnion.mpr ⟨k, ?_⟩
  change (time k : ℝ) ≤ t ∧ t < (time k : ℝ) + θ
  rw [heq]
  constructor
  · exact (show (s : ℝ) ≤ t.toNNReal from hst).trans_eq (Real.coe_toNNReal _ ht.1.1)
  · have h : (t.toNNReal : ℝ) < (s : ℝ) + θ := hts
    rwa [Real.coe_toNNReal _ ht.1.1] at h

/-- A negative sign occurring during a refractory interval has a zero
in its preceding pause window, by continuity and eligibility at the act.
This is a pointwise inclusion and needs no zero-set-null hypothesis. -/
theorem negative_refractory_zero {x : ℝ≥0 → ℝ} (hc : Continuous x) (θ H : ℝ≥0)
    {t : ℝ} (ht : t ∈ refractory x θ H) (hneg : x t.toNNReal < 0) :
    BrownianOccupation.zeroWindow (fun u ↦ x u.toNNReal) θ t := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp ht
  have hst : (time n : ℝ) ≤ t := hn.1
  have hs := event_contact hc θ (event_time n)
  have hcont : Continuous (fun u : ℝ ↦ x u.toNNReal) := hc.comp continuous_real_toNNReal
  obtain ⟨u, hu, hzero⟩ := intermediate_value_Icc' hst hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (x t.toNNReal) (x (time n : ℝ).toNNReal) from by
      simpa only [mem_Icc, Real.toNNReal_coe] using And.intro hneg.le hs)
  refine ⟨u, ⟨max_le ?_ ?_, hu.2⟩, hzero⟩
  · exact (time n).2.trans hu.1
  · have hwidth : t < (time n : ℝ) + θ := hn.2
    linarith [hu.1]

/-- Deterministic ST15 comparison for the existing native first-crossing
recursion. Events in closed `[0,H]` are all counted, including zero and
the right endpoint. Missing later events are permitted. -/
theorem comparison {x : ℝ≥0 → ℝ} (hc : Continuous x) (h0 : 0 ≤ x 0)
    {θ : ℝ≥0} (hθ : 0 < θ) (H : ℝ≥0) :
    0 ≤ (θ : ℝ) * count x θ H - BrownianOccupation.positiveTime (fun t ↦ x t.toNNReal) H ∧
    (θ : ℝ) * count x θ H - BrownianOccupation.positiveTime (fun t ↦ x t.toNNReal) H ≤
      θ + BrownianOccupation.zeroTime (fun t ↦ x t.toNNReal) θ H := by
  let P : Set ℝ := Icc 0 H ∩ {t : ℝ | 0 ≤ x t.toNNReal}
  let Z : Set ℝ := Icc 0 H ∩ {t : ℝ |
    BrownianOccupation.zeroWindow (fun u ↦ x u.toNNReal) θ t}
  let O : Set ℝ := Ioc (H : ℝ) ((H : ℝ) + θ)
  have hU : volume (refractory x θ H) ≠ ∞ := measure_ne_top_of_subset
    (refractory_subset x θ H) measure_Ico_lt_top.ne
  have hP : volume P ≠ ∞ := measure_ne_top_of_subset inter_subset_left
    isCompact_Icc.measure_ne_top
  have hZ : volume Z ≠ ∞ := measure_ne_top_of_subset inter_subset_left
    isCompact_Icc.measure_ne_top
  have hO : volume O ≠ ∞ := measure_Ioc_lt_top.ne
  have hcover : refractory x θ H ⊆ (P ∪ Z) ∪ O := by
    intro t ht
    have hbounds := refractory_subset x θ H ht
    by_cases htH : t ≤ (H : ℝ)
    · apply Or.inl
      by_cases hpos : 0 ≤ x t.toNNReal
      · exact Or.inl ⟨⟨hbounds.1, htH⟩, hpos⟩
      · exact Or.inr ⟨⟨hbounds.1, htH⟩,
          negative_refractory_zero hc θ H ht (lt_of_not_ge hpos)⟩
    · exact Or.inr ⟨lt_of_not_ge htH, hbounds.2.le⟩
  have hlower := measureReal_mono (positive_subset_refractory hc h0 hθ H) hU
  have hupper := measureReal_mono hcover (measure_union_ne_top
    (measure_union_ne_top hP hZ) hO)
  have hsum : volume.real ((P ∪ Z) ∪ O) ≤ volume.real P + volume.real Z + volume.real O :=
    (measureReal_union_le (P ∪ Z) O).trans
      (add_le_add (measureReal_union_le P Z) le_rfl)
  have hover : volume.real O = (θ : ℝ) := by
    simp [O, Real.volume_real_Ioc]
  rw [refractory_length hc hθ H] at hlower hupper
  change volume.real P ≤ _ at hlower
  change _ ≤ volume.real ((P ∪ Z) ∪ O) at hupper
  rw [hover] at hsum
  change 0 ≤ (θ : ℝ) * count x θ H - volume.real P ∧
    (θ : ℝ) * count x θ H - volume.real P ≤ θ + volume.real Z
  constructor <;> linarith

end
end MindFormal.RefractoryOccupation
