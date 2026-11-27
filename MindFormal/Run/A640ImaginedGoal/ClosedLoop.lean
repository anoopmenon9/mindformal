import MindFormal.Run.A640ImaginedGoal.InputCoupling
import MindFormal.Run.A640ImaginedGoal.FirstFocus
import MindFormal.Run.GroupsWorld.NativeClockPrefix
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld ItoFiltration
open scoped NNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

theorem ae_strict_time (a : WithTop ℝ≥0) :
    ∀ᵐ t : ℝ≥0 ∂timeMeasure, (t : WithTop ℝ≥0) ≤ a → (t : WithTop ℝ≥0) < a := by
  induction a using WithTop.recTopCoe with
  | top => exact .of_forall (fun t _ ↦ WithTop.coe_lt_top t)
  | coe a =>
    have hne : ∀ᵐ t : ℝ≥0 ∂timeMeasure, t ≠ a := ae_iff.mpr (by
      simpa using MathFin.ItoIntegralL2.timeMeasure_singleton a)
    filter_upwards [hne] with t ht hle
    exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne (WithTop.coe_le_coe.mp hle) ht)

theorem records_empty_after_cap {Ω : Type*} {N n : ℕ} {V Λ : Type*}
    (reads : PhysicalNativeReads N n V) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)
    {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (H : ℝ≥0) (ω : Ω) (j : ℕ)
    (hj : ⌊(H : ℝ) / pause false⌋₊ + 1 ≤ j) :
    (procRecord reads pause hp hX H ω false).val j = emptyActionSlot (Fin N) := by
  by_cases hf : SlotFull ((procRecord reads pause hp hX H ω false).val j)
  · have hi := pathRecord_full_index reads pause hp H.coe_nonneg (processPath hX H ω) false j hf
    omega
  · exact (pathRecord_chronological reads pause hp H.coe_nonneg
      (processPath hX H ω) false).2.2.2 j (not_not.mp hf)

variable {Ω V Λ J : Type*} {N n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {d e : MindDriftData (Fin N) n V Λ} {a : NativeHSLoading (Fin N) n V Λ J}
  {H : ℝ≥0} {s₀ : Ω → MindState (Fin N) n V Λ}
  {u q v p : ℝ≥0 → Ω → Fin N → ℝ}

set_option maxHeartbeats 1200000 in
-- The stopping argument compares full native records and both original localizations.
/-- Original finite continuations with their own native IV/V histories.
The same strict-past world program is supplied, never equal receipts or
cross-run paths. The stopped comparison derives both agreements internally.
The loading is arbitrary and can depend on the full state, input and pulse. -/
theorem native_prefocus [ℱ.IsRightContinuous]
    (r : NativeInputRealization d a hB H s₀ u q)
    (r' : NativeInputRealization e a hB H s₀ v p)
    (hcoeff : ∀ u s, assembledDrift d u 0 s = assembledDrift e u 0 s)
    (reads : PhysicalNativeReads N n V) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)
    (world : ℝ≥0 → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ)
    (hu : Progressive ℱ u) (hv : Progressive ℱ v)
    (hlocalu : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hlocalv : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖v t ω‖ ≤ R)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hinput : ∀ᵐ ω ∂μ, ∀ t ≤ H, u t ω = world t
      (actionPast t (procRecord reads pause hp r.continuous H ω false)) ω)
    (hinput' : ∀ᵐ ω ∂μ, ∀ t ≤ H, v t ω = world t
      (actionPast t (procRecord reads pause hp r'.continuous H ω false)) ω)
    (hmode : ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ≥0 ∂timeMeasure, t ≤ H → q t ω =
      historyPulse (pause true) (procRecord reads pause hp r.continuous H ω true) t)
    (hmode' : ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ≥0 ∂timeMeasure, t ≤ H → p t ω =
      historyPulse (pause true) (procRecord reads pause hp r'.continuous H ω true) t) :
    ∀ᵐ ω ∂μ,
      (procRecord reads pause hp r.continuous H ω true).val 0 =
        (procRecord reads pause hp r'.continuous H ω true).val 0 ∧
      ∀ t : ℝ≥0, t ≤ H → (t : WithTop ℝ≥0) ≤
          focusStop reads pause hp r.continuous H ω → r.path t ω = r'.path t ω := by
  let cap := ⌊(H : ℝ) / pause false⌋₊ + 1
  let f := focusStop reads pause hp r.continuous H
  let g := focusStop reads pause hp r'.continuous H
  let D := differenceStop reads pause hp r.continuous r'.continuous H cap
  let T (ω : Ω) : WithTop ℝ≥0 := min H (min (f ω) (g ω))
  let τ (ω : Ω) := min (T ω) (D ω)
  have hT : IsStoppingTime ℱ T :=
    (isStoppingTime_const ℱ H).min
      ((focusStop_isStoppingTime reads pause hp r.adapted r.continuous H).min
        (focusStop_isStoppingTime reads pause hp r'.adapted r'.continuous H))
  have hτ : IsStoppingTime ℱ τ := hT.min
    (differenceStop_isStoppingTime reads pause hp r.adapted r'.adapted
      r.continuous r'.continuous H cap)
  have htH (ω : Ω) : τ ω ≤ H := (min_le_left _ _).trans (min_le_left _ _)
  have htf (ω : Ω) : τ ω ≤ f ω :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htg (ω : Ω) : τ ω ≤ g ω :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsame := fixed_receipt_unfocused r r' hcoeff hu hv hlocalu hlocalv hτ hnull (by
    filter_upwards [hinput, hinput', hmode, hmode'] with ω hi hi' hm hm'
    filter_upwards [hm, hm', ae_strict_time (τ ω)] with t hq hp' hlt ht
    have ht' : t ≤ H := WithTop.coe_le_coe.mp (ht.trans (htH ω))
    have hraw : u t ω = v t ω := by
      rw [hi t ht', hi' t ht']
      congr 1
      exact past_before_difference cap _ _
        (pathRecord_chronological _ _ _ _ _ _) (pathRecord_chronological _ _ _ _ _ _)
        (fun j hj ↦ records_empty_after_cap reads pause hp r.continuous H ω j hj)
        (fun j hj ↦ records_empty_after_cap reads pause hp r'.continuous H ω j hj)
        (ht.trans (min_le_right _ _))
    refine ⟨hraw, ?_, ?_⟩
    · rw [hq ht']
      exact record_pulse_before reads pause hp r.continuous H ω t ((hlt ht).trans_le (htf ω))
    · rw [hp' ht']
      exact record_pulse_before reads pause hp r'.continuous H ω t ((hlt ht).trans_le (htg ω)))
  filter_upwards [hsame] with ω hs
  have htop : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (htH ω)
  lift τ ω to ℝ≥0 using htop with κ hκ
  have hκH : κ ≤ H := WithTop.coe_le_coe.mp (by rw [hκ]; exact htH ω)
  have hpath : ∀ t ≤ κ, r.path t ω = r'.path t ω := by
    intro t ht
    exact hs t (WithTop.coe_le_coe.mpr ht)
  have hXX := procRecords_prefix reads pause hp r.continuous r.continuous hκH ω
    (fun _ _ ↦ rfl)
  have hXY := procRecords_prefix reads pause hp r.continuous r'.continuous hκH ω hpath
  have hc := hXX.symm.trans hXY
  have hslots (c : Bool) (j : ℕ) :
      (censorHistory κ (procRecord reads pause hp r.continuous H ω c)).val j =
        (censorHistory κ (procRecord reads pause hp r'.continuous H ω c)).val j :=
    congrArg (fun z ↦ (z c).val.val j) hc
  have hD : ¬D ω ≤ κ := by
    intro hd
    obtain ⟨j, _, hj⟩ := (firstDifference_le cap _ _
      (pathRecord_chronological _ _ _ _ _ _) (pathRecord_chronological _ _ _ _ _ _) κ).mp hd
    exact hj (hslots false j)
  have hTeq : (κ : WithTop ℝ≥0) = T ω := by
    rcases min_choice (T ω) (D ω) with hl | hr
    · rw [hκ]; exact hl
    · exact False.elim (hD (by rw [hκ]; exact hr.ge))
  have hfirst : (procRecord reads pause hp r.continuous H ω true).val 0 =
      (procRecord reads pause hp r'.continuous H ω true).val 0 := by
    by_contra hn
    have hfull : SlotFull ((procRecord reads pause hp r.continuous H ω true).val 0) ∨
        SlotFull ((procRecord reads pause hp r'.continuous H ω true).val 0) := by
      by_contra hnone
      push Not at hnone
      exact hn (((pathRecord_chronological _ _ _ _ _ _).2.2.2 0 (not_not.mp hnone.1)).trans
        ((pathRecord_chronological _ _ _ _ _ _).2.2.2 0 (not_not.mp hnone.2)).symm)
    have hmin : min (f ω) (g ω) ≤ H := by
      rcases hfull with hl | hr
      · apply (min_le_left _ _).trans
        exact (eventTime_le _ H).mpr ⟨hl,
          procRecord_slotTime_le reads pause hp r.continuous H ω true 0 hl⟩
      · apply (min_le_right _ _).trans
        exact (eventTime_le _ H).mpr ⟨hr,
          procRecord_slotTime_le reads pause hp r'.continuous H ω true 0 hr⟩
    have hcut : differentTime ((procRecord reads pause hp r.continuous H ω true).val 0)
        ((procRecord reads pause hp r'.continuous H ω true).val 0) ≤ κ := by
      rw [differentTime, ite_eq_right hn]
      change min (f ω) (g ω) ≤ (κ : WithTop ℝ≥0)
      rw [hTeq]
      exact (min_eq_right hmin).ge
    have hneq := (differentTime_le _ _ κ).mp hcut
    have hcX := censor_visible (procRecord reads pause hp r.continuous H ω true)
      (pathRecord_chronological reads pause hp H.coe_nonneg
        (processPath r.continuous H ω) true) κ 0
    have hcY := censor_visible (procRecord reads pause hp r'.continuous H ω true)
      (pathRecord_chronological reads pause hp H.coe_nonneg
        (processPath r'.continuous H ω) true) κ 0
    rw [← hcX, ← hcY] at hneq
    exact hneq (hslots true 0)
  refine ⟨hfirst, ?_⟩
  intro t ht htfirst
  have hfg : f ω = g ω := congrArg eventTime hfirst
  apply hs
  rw [hTeq]
  exact le_min (WithTop.coe_le_coe.mpr ht) (le_min htfirst (by rwa [← hfg]))

end
end MindFormal.A640ImaginedGoal
