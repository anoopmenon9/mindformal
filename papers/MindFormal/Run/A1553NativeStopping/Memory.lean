/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.NativeStart
import MindFormal.Run.A1553NativeStopping.ReplayClock
import MindFormal.Run.A759CompleteRestart.Compose

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set MeasureTheory ProbabilityTheory A699Shared A759CompleteRestart A1067NativeFlowKernel
  RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {N : ℕ}

/-- The last strict-past focus label remains available after its pulse expires. -/
def memoryLabel : FocusMemory N → Option (Fin N)
  | .inl _ => none
  | .inr (i, _) => some i

theorem measurable_memoryLabel : Measurable (memoryLabel (N := N)) :=
  Measurable.sumElim measurable_const (measurable_of_countable _ |>.comp measurable_fst)

theorem focusPulse_eq (ρ : ℝ) (a : FocusMemory N) (i : Fin N) :
    focusPulse ρ a i = if memoryLabel a = some i then focusDebt ρ a else 0 := by
  rcases a with _ | ⟨j, t⟩ <;> simp [memoryLabel, focusPulse, focusDebt]

/-- Advance the pre-reset memory through a strict elapsed history. -/
def advanceMemory (a : FocusMemory N) (t : ℝ≥0) (h : FiniteActionHistory (Fin N)) : FocusMemory N :=
  if nextIndex h = 0 then
    match a with
    | .inl _ => .inl ()
    | .inr (j, age) => .inr (j, age + t)
  else
    let s := h.val (nextIndex h - 1)
    match s.2 with
    | .inl j => .inr (j, ((t : ℝ) - s.1).toNNReal)
    | .inr _ => .inl ()

theorem measurable_advanceMemory {U : Type*} [MeasurableSpace U] {a : U → FocusMemory N}
    {t : U → ℝ≥0} {h : U → FiniteActionHistory (Fin N)}
    (ha : Measurable a) (ht : Measurable t) (hh : Measurable h) :
    Measurable (fun u ↦ advanceMemory (a u) (t u) (h u)) := by
  have hi := nextIndex_measurable.comp hh
  have hs := history_slot_measurable.comp (hh.prodMk (hi.sub_const 1))
  let age : FocusMemory N → ℝ≥0
    | .inl _ => 0
    | .inr (_, d) => d
  have hage : Measurable age := Measurable.sumElim measurable_const measurable_snd
  have h₀₀ : Measurable (fun v : Option (Fin N) × ℝ≥0 ↦
      (match v.1 with
        | none => Sum.inl ()
        | some j => Sum.inr (j,v.2) : FocusMemory N)) := by
    apply measurable_from_prod_countable_right
    intro l
    cases l
    · exact measurable_const
    · exact measurable_inr.comp (measurable_const.prodMk measurable_id)
  have h₀ : Measurable (fun v : FocusMemory N × ℝ≥0 ↦
      (match v.1 with
        | .inl _ => Sum.inl ()
        | .inr (j,d) => Sum.inr (j,d + v.2) : FocusMemory N)) := by
    convert h₀₀.comp ((measurable_memoryLabel.comp measurable_fst).prodMk
      ((hage.comp measurable_fst).add measurable_snd)) using 1
    funext v
    rcases v with ⟨a, t⟩
    rcases a with _ | ⟨j,d⟩ <;> rfl
  have h₁ : Measurable (fun v : (ℝ × ℝ) × (Fin N ⊕ Unit) ↦
      (match v.2 with
        | .inl j => Sum.inr (j, (v.1.1 - v.1.2).toNNReal)
        | .inr _ => Sum.inl () : FocusMemory N)) := by
    apply measurable_from_prod_countable_left
    intro l
    rcases l with j | _
    · exact measurable_inr.comp
        (measurable_const.prodMk (measurable_fst.sub measurable_snd).real_toNNReal)
    · exact measurable_const
  exact (h₀.comp (ha.prodMk ht)).ite (measurableSet_eq_fun hi measurable_const)
    (h₁.comp (((measurable_coe_nnreal_real.comp ht).prodMk hs.fst).prodMk hs.snd))

theorem advanceMemory_compose (a : FocusMemory N) (s t : ℝ≥0)
    (P Q : FiniteActionHistory (Fin N))
    (hpast : ∀ j i, (P.val j).2 = .inl i → (P.val j).1 ≤ (s : ℝ)) :
    advanceMemory (advanceMemory a s P) t Q =
      advanceMemory a (s + t) (joinHistory (s : ℝ) P Q) := by
  obtain ⟨hn, hf, hp⟩ := join_last (s : ℝ) P Q
  by_cases hQ : nextIndex Q = 0
  · have he : nextIndex (joinHistory (s : ℝ) P Q) = nextIndex P := by omega
    by_cases hP : nextIndex P = 0
    · rcases a with _ | ⟨j, d⟩ <;> simp [advanceMemory, he, hP, hQ, add_assoc]
    · obtain ⟨j, hj⟩ := last_slot_occupied hP
      have hslot := hp hQ hP
      rw [hQ, add_zero] at hslot
      have hPbefore := hpast _ j hj
      simp only [advanceMemory, hQ, hP, he, hslot, hj, ite_true, ite_false, NNReal.coe_add]
      congr 2
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hPbefore),
        Real.coe_toNNReal]
      · ring
      · linarith [t.coe_nonneg]
  · obtain ⟨j, hj⟩ := last_slot_occupied hQ
    have hj' := hf hQ j hj
    have he : nextIndex P + nextIndex Q ≠ 0 := by omega
    simp only [advanceMemory, hQ, hn, he, ite_false, hj, hj', NNReal.coe_add]
    congr 2
    ring_nf

/-- The remaining release and pulse are exactly those decoded from the
latest focus, even when the focus window has already expired. -/
theorem advanceMemory_decode (ρ : ℝ) (hρ : 0 < ρ) (a : FocusMemory N) (t : ℝ≥0)
    (h : FiniteActionHistory (Fin N))
    (hbefore : ∀ j i, (h.val j).2 = .inl i → (h.val j).1 ≤ (t : ℝ))
    (hrelease : ∀ j i, (h.val j).2 = .inl i → (focusDebt ρ a : ℝ) ≤ (h.val j).1) :
    focusDebt ρ (advanceMemory a t h) = remainingRelease t ρ (focusDebt ρ a) h ∧
    focusPulse ρ (advanceMemory a t h) = remainingPulse t ρ (focusPulse ρ a) h := by
  have hneg : (-(t : ℝ)).toNNReal = 0 := Real.toNNReal_eq_zero.mpr (neg_nonpos.mpr t.coe_nonneg)
  by_cases h₀ : nextIndex h = 0
  · have dec (age : ℝ≥0) :
        (ρ - (↑(age + t) : ℝ)).toNNReal = (↑((ρ - (age : ℝ)).toNNReal) - (t : ℝ)).toNNReal := by
      rw [NNReal.coe_add, Real.coe_toNNReal']
      by_cases he : 0 ≤ ρ - (age : ℝ)
      · rw [max_eq_left he]
        congr 1
        ring
      · rw [max_eq_right (le_of_not_ge he), Real.toNNReal_eq_zero.mpr, Real.toNNReal_eq_zero.mpr]
        · linarith [t.coe_nonneg]
        · linarith [t.coe_nonneg]
    constructor
    · rcases a with _ | ⟨i, age⟩
      · simp [advanceMemory, h₀, focusDebt, remainingRelease, release, hneg]
      · simpa only [advanceMemory, h₀, ite_true, focusDebt, remainingRelease, release,
          max_eq_left (NNReal.coe_nonneg _)] using dec age
    · funext i
      rcases a with _ | ⟨j, age⟩
      · simp [advanceMemory, h₀, focusPulse, remainingPulse, hneg]
      · by_cases he : j = i
        · simpa [advanceMemory, h₀, focusPulse, remainingPulse, he, hneg] using dec age
        · simp [advanceMemory, h₀, focusPulse, remainingPulse, he, hneg]
  · obtain ⟨j, hj⟩ := last_slot_occupied h₀
    let e := (h.val (nextIndex h - 1)).1
    have hb : e ≤ (t : ℝ) := hbefore _ j hj
    have hr : (focusDebt ρ a : ℝ) ≤ e := hrelease _ j hj
    have he : (ρ - (↑(((t : ℝ) - e).toNNReal) : ℝ)).toNNReal =
        (e + ρ - (t : ℝ)).toNNReal := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hb)]
      congr 1
      ring
    have hd : max (focusDebt ρ a : ℝ) (e + ρ) = e + ρ :=
      max_eq_right (by linarith)
    constructor
    · rw [remainingRelease, release, ite_eq_right h₀]
      change focusDebt ρ (advanceMemory a t h) = (max (focusDebt ρ a : ℝ) (e + ρ) - ↑t).toNNReal
      rw [hd]
      simpa only [advanceMemory, h₀, ite_false, hj, focusDebt] using he
    · funext i
      have hz : ((focusPulse ρ a i : ℝ) - (t : ℝ)).toNNReal = 0 := by
        apply Real.toNNReal_eq_zero.mpr
        rw [focusPulse_eq]
        by_cases hi : memoryLabel a = some i
        · rw [ite_eq_left hi]
          exact sub_nonpos.mpr (hr.trans hb)
        · rw [ite_eq_right hi, NNReal.coe_zero]
          exact sub_nonpos.mpr t.coe_nonneg
      rw [remainingPulse, hz, zero_max]
      by_cases hi : j = i
      · subst i
        rw [ite_eq_left (show nextIndex h ≠ 0 ∧ (h.val (nextIndex h - 1)).2 = Sum.inl j
          from ⟨h₀, hj⟩)]
        simpa only [advanceMemory, h₀, ite_false, hj, focusPulse, ite_true] using he
      · simp only [advanceMemory, h₀, ite_false, hj, focusPulse,
          Sum.inl.injEq, hi, and_false]

end
end MindFormal.A1553NativeStopping
