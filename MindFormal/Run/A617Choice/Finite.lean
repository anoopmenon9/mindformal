import MindFormal.Run.A595Finite.Template
import MindFormal.Tools.A617Choice.Held

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : A595Finite.Parameters E a H}
  {C : A595Finite.Read P}

/-- RT1.7's held rest-start comparison and primitive local-read calibration
on the complete F1 box. It supplies no successful trajectory or winner.
Every unoffered output is charged by its own strict reference guard bound.
The actual release includes the carried refractory clock and prior marks. -/
structure HeldRead (C : A595Finite.Read P) where
  clock : Bool
  bounds : A595Finite.RaceBounds C clock
  offered : Fin (N a) → Bool
  ν : ℝ
  ν_pos : 0 < ν
  target : Fin (N a) → ℝ
  target_nonneg : ∀ i, 0 ≤ target i
  need : Fin (N a) → ℝ
  error : ℝ
  error_nonneg : 0 ≤ error
  need_pos : ∀ i, offered i = true → error < need i
  guard_eq : ∀ t ∈ Icc 0 (H : ℝ), ∀ i, offered i = true →
    bounds.guard t i = held ν (target i) t - need i
  error_le : ∀ t ∈ Icc 0 (H : ℝ), ∀ i, offered i = true →
    bounds.guardError t i ≤ error
  unoffered : ∀ t ∈ Icc 0 (H : ℝ), ∀ i, offered i = false →
    bounds.guard t i < -bounds.guardError t i

namespace HeldRead
variable (D : HeldRead C)

theorem inner {ω : Ω} (h : C.Certified ω) (slot : ℕ) (w : Fin (N a))
    (released : E.observed.nativeRelease H ω a D.clock slot = 0)
    (offered : D.offered w = true)
    (deadline : D.need w + D.error < held D.ν (D.target w) H)
    (pair : ∀ j, j ≠ w → D.offered j = true → 0 < D.target j →
      (D.need w + D.error) * D.target j < (D.need j - D.error) * D.target w) :
    ∃ t ∈ Icc 0 (H : ℝ),
      (E.observed.records H ω a D.clock).val.val slot = (t, Sum.inl w) := by
  have hb : 0 < D.need w + D.error := by
    linarith [D.need_pos w offered, D.error_nonneg]
  have hi : 0 < D.target w := by
    by_contra hn
    have hz : D.target w = 0 := le_antisymm (le_of_not_gt hn) (D.target_nonneg w)
    simp only [hz, held, zero_mul] at deadline
    linarith
  obtain ⟨u, hu, hit⟩ := held_crossing H.coe_nonneg hb deadline
  have rival (t : ℝ) (ht : t ∈ Icc 0 u) (j : Fin (N a)) (hj : j ≠ w) :
      D.bounds.guard t j < -D.bounds.guardError t j := by
    have htH : t ∈ Icc 0 (H : ℝ) := ⟨ht.1, ht.2.trans hu.2.le⟩
    cases ho : D.offered j with
    | false => exact D.unoffered t htH j ho
    | true =>
      rw [D.guard_eq t htH j ho]
      have he := D.error_le t htH j ho
      have hju : held D.ν (D.target j) u < D.need j - D.error := by
        by_cases hp : 0 < D.target j
        · exact held_pair hi hit (pair j hj ho hp)
        · have hz : D.target j = 0 :=
            le_antisymm (le_of_not_gt hp) (D.target_nonneg j)
          simpa only [hz, held, zero_mul] using sub_pos.mpr (D.need_pos j ho)
      have hmono := held_monotone D.ν_pos.le (D.target_nonneg j) ht.2
      linarith
  obtain ⟨t, ht, he⟩ := h.native_mark D.bounds slot w (l := 0) (u := u)
    le_rfl hu.1.le hu.2.le (by rw [released]; exact hu.1.le)
    (by intro t ht hneg; rw [released] at ht; exact False.elim (not_lt_of_ge ht hneg))
    (by rw [D.guard_eq u ⟨hu.1.le, hu.2.le⟩ w offered, hit]
        linarith [D.error_le u ⟨hu.1.le, hu.2.le⟩ w offered])
    (by intro t ht j hj hqual; exact False.elim (not_lt_of_ge hqual (rival t ht j hj)))
  exact ⟨t, ⟨ht.1, ht.2.trans hu.2.le⟩, he⟩

theorem defers {ω : Ω} (h : C.Certified ω) (slot : ℕ)
    (quiet : ∀ j, D.offered j = true → held D.ν (D.target j) H < D.need j - D.error) :
    (E.observed.records H ω a D.clock).val.val slot = emptyActionSlot (Fin (N a)) := by
  apply h.native_defers D.bounds slot
  intro t ht j
  have ht0 : 0 ≤ t := (E.observed.release a ω D.clock).coe_nonneg.trans
    ((le_max_right _ _).trans ht.1)
  cases ho : D.offered j with
  | false => exact D.unoffered t ⟨ht0, ht.2⟩ j ho
  | true =>
    rw [D.guard_eq t ⟨ht0, ht.2⟩ j ho]
    have he := D.error_le t ⟨ht0, ht.2⟩ j ho
    have hm := held_monotone D.ν_pos.le (D.target_nonneg j) ht.2
    linarith [quiet j ho]

theorem outer {ω : Ω} (h : C.Certified ω) (slot : ℕ) (w : Fin (N a)) (t : ℝ)
    (released : E.observed.nativeRelease H ω a D.clock slot = 0)
    (hit : (E.observed.nativeSearch H ω a D.clock slot).event = some (t, w)) :
    D.offered w = true ∧ t ∈ Ioc 0 (H : ℝ) ∧
      D.need w - D.error ≤ held D.ν (D.target w) H ∧
      ∀ j, D.offered j = true →
        (D.need w - D.error) * D.target j ≤ (D.need j + D.error) * D.target w := by
  have ha := (E.observed.nativeSearch H ω a D.clock slot).attained t w hit
  rw [released] at ha
  have htH : t ∈ Icc 0 (H : ℝ) := ⟨ha.1, ha.2.1⟩
  have hgw := abs_le.mp (h.guard D.bounds htH w)
  have ho : D.offered w = true := by
    cases hh : D.offered w with
    | false => have hq := D.unoffered t htH w hh; linarith [ha.2.2, hgw.2]
    | true => rfl
  have hw : D.need w - D.error ≤ held D.ν (D.target w) t := by
    rw [D.guard_eq t htH w ho] at hgw
    linarith [ha.2.2, hgw.2, D.error_le t htH w ho]
  have htp : 0 < t := by
    by_contra hn
    have hz : t = 0 := le_antisymm (le_of_not_gt hn) htH.1
    rw [hz, held_zero] at hw
    linarith [D.need_pos w ho]
  refine ⟨ho, ⟨htp, htH.2⟩,
    hw.trans (held_monotone D.ν_pos.le (D.target_nonneg w) htH.2), ?_⟩
  intro j hj
  have hr : held D.ν (D.target j) t ≤ D.need j + D.error := by
    have hb : Ico 0 t ⊆ {s | held D.ν (D.target j) s ≤ D.need j + D.error} := by
      intro s hs
      change held D.ν (D.target j) s ≤ D.need j + D.error
      have hn := (E.observed.nativeSearch H ω a D.clock slot).earliest t w hit s
        (by rw [released]; exact hs.1) hs.2 j
      have hgj := abs_le.mp (h.guard D.bounds ⟨hs.1, hs.2.le.trans htH.2⟩ j)
      rw [D.guard_eq s ⟨hs.1, hs.2.le.trans htH.2⟩ j hj] at hgj
      linarith [hgj.1, D.error_le s ⟨hs.1, hs.2.le.trans htH.2⟩ j hj]
    have hc := closure_minimal hb (isClosed_le (held_continuous D.ν (D.target j)) continuous_const)
    apply hc
    rw [closure_Ico htp.ne]
    exact ⟨htp.le, le_rfl⟩
  exact held_outer_pair (D.target_nonneg w) (D.target_nonneg j) hw hr

end HeldRead
end
end MindFormal.A617Choice
