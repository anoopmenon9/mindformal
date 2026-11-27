/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.PhaseReplay
import MindFormal.Run.A1067NativeFlowKernel.Ident

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set MeasureTheory GroupsWorld ContinuousMap A1067NativeFlowKernel
open scoped NNReal

variable {N n p q m : ℕ} {H : ℝ≥0}

theorem horizon_toNNReal_le (t : HorizonTime (H : ℝ)) : (t : ℝ).toNNReal ≤ H :=
  Real.toNNReal_le_iff_le_coe.mpr t.2.2

theorem phaseTime_of_horizon (t : HorizonTime (H : ℝ)) :
    phaseTime H (t : ℝ).toNNReal = t := by
  apply Subtype.ext
  simp [phaseTime, Real.coe_toNNReal _ t.2.1, t.2.2]

theorem continuous_nnsub : Continuous (fun x : ℝ≥0 × ℝ≥0 ↦ x.1 - x.2) := by
  change Continuous (fun x : ℝ≥0 × ℝ≥0 ↦ (((x.1 : ℝ) - (x.2 : ℝ))).toNNReal)
  exact continuous_real_toNNReal.comp
    ((NNReal.continuous_coe.comp continuous_fst).sub (NNReal.continuous_coe.comp continuous_snd))

/-- Append a new phase over a given calendar interval. Subtracting the new
path's initial value makes the splice continuous for every Wiener code. -/
def pastePhase (pre next : PhasePath H N n p q) (a b : ℝ≥0) : PhasePath H N n p q :=
  ⟨fun t ↦ pre (phaseTime H (min (t : ℝ).toNNReal a)) +
      (next (phaseTime H (min (t : ℝ).toNNReal b - a)) - next (phaseTime H 0)), by
    have ht : Continuous (fun t : HorizonTime (H : ℝ) ↦ (t : ℝ).toNNReal) :=
      continuous_real_toNNReal.comp continuous_subtype_val
    exact (pre.continuous.comp ((continuous_phaseTime H).comp (ht.min continuous_const))).add
      ((next.continuous.comp ((continuous_phaseTime H).comp
        (continuous_nnsub.comp ((ht.min continuous_const).prodMk continuous_const)))).sub
        continuous_const)⟩

theorem measurable_pastePhase {U : Type*} [MeasurableSpace U]
    {pre next : U → PhasePath H N n p q} {a b : U → ℝ≥0}
    (hp : Measurable pre) (hn : Measurable next) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun u ↦ pastePhase (pre u) (next u) (a u) (b u)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hc : Measurable (fun _ : U ↦ (t : ℝ).toNNReal) := measurable_const
  have h₁ := hp.prodMk ((continuous_phaseTime H).measurable.comp (hc.min ha))
  have h₂ := hn.prodMk ((continuous_phaseTime H).measurable.comp
    (continuous_nnsub.measurable.comp ((hc.min hb).prodMk ha)))
  exact (continuous_eval.measurable.comp h₁).add
    ((continuous_eval.measurable.comp h₂).sub ((continuous_eval_const _).measurable.comp hn))

theorem pastePhase_prefix (pre next : PhasePath H N n p q) (a b : ℝ≥0)
    {t : ℝ≥0} (ht : t ≤ H) (hta : t ≤ a) :
    pastePhase pre next a b (phaseTime H t) = pre (phaseTime H t) := by
  have h : min t b - a = 0 := tsub_eq_zero_of_le ((min_le_left _ _).trans hta)
  simp [pastePhase, phaseTime_toNNReal ht, min_eq_left hta, h]

/-- Matching closed prefixes splice to a matching closed prefix. -/
theorem pastePhase_agrees {pre next : PhasePath H N n p q} {a b c : ℝ≥0}
    (hc : c ≤ b) {X : ℝ≥0 → St N n p q}
    (hp : ∀ t ≤ a, pre (phaseTime H t) = X t)
    (hn : ∀ s ≤ H, s ≤ c - a → next (phaseTime H s) = X (a + s))
    {t : ℝ≥0} (ht : t ≤ H) (htc : t ≤ c) :
    pastePhase pre next a b (phaseTime H t) = X t := by
  by_cases hta : t ≤ a
  · rw [pastePhase_prefix pre next a b ht hta, hp t hta]
  have hat : a ≤ t := le_of_not_ge hta
  have hta' : t - a ≤ H := tsub_le_self.trans ht
  have hz := hn 0 zero_le zero_le
  have hn' := hn (t - a) hta' (tsub_le_tsub_right htc a)
  change pre (phaseTime H (min ((phaseTime H t : HorizonTime (H : ℝ)) : ℝ).toNNReal a)) +
    (next (phaseTime H (min ((phaseTime H t : HorizonTime (H : ℝ)) : ℝ).toNNReal b - a)) -
      next (phaseTime H 0)) = _
  rw [phaseTime_toNNReal ht, min_eq_right hat, min_eq_left (htc.trans hc), hp a le_rfl, hn', hz,
    add_zero, add_tsub_cancel_of_le hat, add_comm (X a), sub_add_cancel]

variable (I : EquationInstance N n (Fin p) (Fin q) (Fin m))
  (positive : ∀ c, 0 < I.pause c)

/-- The closed native search on a continuous candidate, with its actual entering
eligibility. The priority rule is applied by the native clock. -/
def phaseSlot (r : ℝ≥0) (P : PhasePath H N n p q) (c : Bool) (j : ℕ) : ActionSlot (Fin N) :=
  (carriedPathRecord I.reads I.pause positive (fun b ↦ if b then r else 0) H.coe_nonneg P c).val j

theorem measurable_phaseSlot {U : Type*} [MeasurableSpace U]
    {r : U → ℝ≥0} {P : U → PhasePath H N n p q}
    (hr : Measurable r) (hP : Measurable P) (c : Bool) (j : ℕ) :
    Measurable (fun u ↦ phaseSlot I positive (r u) (P u) c j) := by
  have hrem : Measurable (fun u ↦ fun b : Bool ↦ if b then r u else 0) := by
    apply Measurable.of_eval
    intro b
    cases b
    · exact measurable_const
    · exact hr
  exact ((measurable_pi_apply j).comp measurable_subtype_coe).comp
    (measurable_carriedPathRecord I.reads I.pause positive H.coe_nonneg _ hrem hP c)

/-- Calendar time of the slot, with the terminal boundary used for an empty slot. -/
def phaseHit (H : ℝ≥0) (s : ActionSlot (Fin N)) : ℝ≥0 :=
  match s.2 with
  | .inl _ => min H s.1.toNNReal
  | .inr _ => H

def phaseLabel (s : ActionSlot (Fin N)) : Option (Fin N) :=
  match s.2 with
  | .inl i => some i
  | .inr _ => none

theorem measurable_phaseHit (H : ℝ≥0) : Measurable (phaseHit (N := N) H) := by
  apply measurable_from_prod_countable_left
  intro l
  cases l
  · exact measurable_const.min measurable_id.real_toNNReal
  · exact measurable_const

theorem measurable_phaseLabel : Measurable (phaseLabel (N := N)) := by
  apply measurable_from_prod_countable_left
  intro l
  cases l <;> exact measurable_const

theorem phaseHit_le (s : ActionSlot (Fin N)) : phaseHit H s ≤ H := by
  unfold phaseHit
  cases s.2
  · exact min_le_left _ _
  · rfl

variable {positive I}

/-- Agreement up to the actual next focus (or through the deadline if there
is no focus) identifies the exact slot, including ties and a focus at H. -/
theorem phaseSlot_agrees {r : ℝ≥0} {P X : PhasePath H N n p q} (c : Bool) (j : ℕ)
    (hPX : ∀ t : HorizonTime (H : ℝ), (t : ℝ).toNNReal ≤
      phaseHit H (phaseSlot I positive r X c j) → P t = X t) :
    phaseSlot I positive r P c j = phaseSlot I positive r X c j := by
  classical
  set sl := phaseSlot I positive r X c j
  by_cases hfull : SlotFull sl
  · obtain ⟨y, _, hy, hy₀, hyH⟩ :=
      carriedPathRecord_full I.reads I.pause positive (fun b ↦ if b then r else 0)
        H.coe_nonneg X c j hfull
    have he : sl = (y.1, .inl y.2) := hy
    have hhit : (phaseHit H sl : ℝ) = y.1 := by
      have hb : y.1.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr hyH
      rw [he]
      simp [phaseHit, hb, Real.coe_toNNReal _ hy₀]
    have hag : ∀ t : HorizonTime (H : ℝ), (t : ℝ) ≤ y.1 → X t = P t := by
      intro t ht
      symm
      apply hPX t
      exact Real.toNNReal_le_iff_le_coe.mpr (hhit ▸ ht)
    exact carriedPathRecord_transfer I.reads I.pause positive (fun b ↦ if b then r else 0)
      H.coe_nonneg X P hag c j hfull (by rw [hy])
  · have hhit : phaseHit H sl = H := by
      have h : sl.2 = Sum.inr () := not_ne_iff.mp hfull
      simp only [phaseHit, h]
    have hh : P = X := ContinuousMap.ext fun t ↦
      hPX t (hhit.symm ▸ horizon_toNNReal_le t)
    rw [hh]

end
end MindFormal.A1553NativeStopping
