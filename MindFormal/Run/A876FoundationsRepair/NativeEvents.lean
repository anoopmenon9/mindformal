import MindFormal.Run.A876FoundationsRepair.AcceptedStages
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter ItoFiltration GroupsWorld GroupsWorld.PrimitiveGroup
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {H : ℝ≥0}

theorem stage_censor_eq (s s' : G.Stage hB) {ω : Ω} {θ : WithTop ℝ≥0}
    (hag : ∀ a (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ θ → s.state a t ω = s'.state a t ω)
    (a : A) (c : Bool) :
    censorHistory θ (s.records H ω a c).val = censorHistory θ (s'.records H ω a c).val := by
  apply Subtype.ext
  funext j
  rw [censorHistory_val, censorHistory_val]
  let p := (s.records H ω a c).val.val j
  let p' := (s'.records H ω a c).val.val j
  have htr : SlotFull p → slotTime p ≤ θ → p' = p := fun hf ht ↦
    carriedProcRecords_transfer _ _ _ (G.release a) (s.continuous a) (s'.continuous a)
      H (fun t ht ↦ (hag a t ht).symm) c j hf ht
  have htr' : SlotFull p' → slotTime p' ≤ θ → p = p' := fun hf ht ↦
    carriedProcRecords_transfer _ _ _ (G.release a) (s'.continuous a) (s.continuous a)
      H (hag a) c j hf ht
  change (if slotTime p ≤ θ then p else emptyActionSlot _) =
    (if slotTime p' ≤ θ then p' else emptyActionSlot _)
  by_cases he : p = p'
  · rw [he]
  · have hn : ¬ (SlotFull p ∧ slotTime p ≤ θ) := fun h ↦ he (htr h.1 h.2).symm
    have hn' : ¬ (SlotFull p' ∧ slotTime p' ≤ θ) := fun h ↦ he (htr' h.1 h.2)
    have hcens (q : ActionSlot (Fin (N a)))
        (hq : ¬ SlotFull q → q = emptyActionSlot _) (hn : ¬ (SlotFull q ∧ slotTime q ≤ θ)) :
        (if slotTime q ≤ θ then q else emptyActionSlot _) = emptyActionSlot _ := by
      split_ifs with ht
      · by_cases hf : SlotFull q
        · exact False.elim (hn ⟨hf, ht⟩)
        · exact hq hf
      · rfl
    rw [hcens p (fun hf ↦ (s.records H ω a c).property.2.2.2 j (not_not.mp hf)) hn,
      hcens p' (fun hf ↦ (s'.records H ω a c).property.2.2.2 j (not_not.mp hf)) hn']

theorem stage_nextTime_eq (s s' : G.Stage hB) {ω : Ω}
    (htime : s.time ω = s'.time ω) (hhist : s.hist ω = s'.hist ω)
    (hag : ∀ a (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ min (s.nextTime H ω) (s'.nextTime H ω) →
      s.state a t ω = s'.state a t ω) : s.nextTime H ω = s'.nextTime H ω := by
  have step (s s' : G.Stage hB) (htime : s.time ω = s'.time ω)
      (hhist : s.hist ω = s'.hist ω)
      (hag : ∀ a (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ s.nextTime H ω →
        s'.state a t ω = s.state a t ω) : s'.nextTime H ω ≤ s.nextTime H ω := by
    by_cases htop : s.nextTime H ω = ⊤
    · rw [htop]; exact le_top
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp htop
    obtain ⟨a, ha⟩ := s.nextTime_attained H htop
    have hfirst : firstNew (G.clockCap H) (s.records H ω a) (s.hist ω a) ≤ b := by
      calc
        _ ≤ s.memberNext H a ω := le_max_right _ _
        _ = s.nextTime H ω := ha.symm
        _ = b := hb.symm
    obtain ⟨c, j, hj, hf, hn, ht⟩ := (firstNew_le_iff _ _ _ b).mp hfirst
    have htr := carriedProcRecords_transfer _ _ _ (G.release a)
      (s.continuous a) (s'.continuous a) H (hag a) c j hf (ht.trans_eq hb)
    change (s'.records H ω a c).val.val j = (s.records H ω a c).val.val j at htr
    have hfirst' : firstNew (G.clockCap H) (s'.records H ω a) (s'.hist ω a) ≤ b := by
      apply (firstNew_le_iff _ _ _ b).mpr
      refine ⟨c, j, hj, ?_, ?_, ?_⟩
      · rwa [htr]
      · rwa [← hhist]
      · rwa [htr]
    calc
      s'.nextTime H ω ≤ s'.memberNext H a ω := s'.nextTime_le_member H ω a
      _ ≤ b := max_le (by rw [← htime, hb]; exact s.le_nextTime H ω) hfirst'
      _ = s.nextTime H ω := hb
  rcases le_total (s.nextTime H ω) (s'.nextTime H ω) with h | h
  · exact le_antisymm h (step s s' htime hhist
      (fun a t ht ↦ (hag a t (by rwa [min_eq_left h])).symm))
  · exact le_antisymm (step s' s htime.symm hhist.symm
      (fun a t ht ↦ hag a t (by rwa [min_eq_right h]))) h

variable [ℱ.IsRightContinuous]

/-- Full original-ground input/start localization is already inside each
native response. This step compares the two actual feedback equations up to
the earlier next native event, without any global moment assumption. -/
theorem accepted_paths (r r' : FiniteNativeContinuation G hB H) (k : ℕ)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hh : ∀ᵐ ω ∂μ, (acceptedStage r k).hist ω = (acceptedStage r' k).hist ω) :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), (t : WithTop ℝ≥0) ≤
      min ((acceptedStage r k).nextTime H ω) ((acceptedStage r' k).nextTime H ω) →
        r.carrier.state a t ω = r'.carrier.state a t ω := by
  have hargs : ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ≥0 ∂MathFin.ItoIntegralL2.timeMeasure,
      (t : WithTop ℝ≥0) ≤
        min ((acceptedStage r k).nextTime H ω) ((acceptedStage r' k).nextTime H ω) →
      r.carrier.input t ω = r'.carrier.input t ω ∧ r.carrier.mode t ω = r'.carrier.mode t ω := by
    filter_upwards [hh, accepted_input r k, accepted_input r' k,
      accepted_mode r k, accepted_mode r' k] with ω hh hi hi' hm hm'
    filter_upwards [hm, hm'] with t hm hm' ht
    rw [hi t (ht.trans (min_le_left _ _)), hi' t (ht.trans (min_le_right _ _)),
      hm (ht.trans (min_le_left _ _)), hm' (ht.trans (min_le_right _ _)), hh]
    exact ⟨rfl, rfl⟩
  have he (a : A) := (r.carrier.response a).eq_of_ae_agree_until (r'.carrier.response a)
    (progressive_group_apply r.carrier.input_progressive a)
    (progressive_group_apply r'.carrier.input_progressive a)
    (locallyBounded_group_apply r.carrier.input_locallyBounded a)
    (locallyBounded_group_apply r'.carrier.input_locallyBounded a)
    (((acceptedStage r k).nextTime_stop H).min ((acceptedStage r' k).nextTime_stop H)) hnull
    (by
      filter_upwards [hargs] with ω hω
      filter_upwards [hω] with t ht hstop
      exact ⟨congrFun (ht hstop).1 a, congrFun (ht hstop).2 a⟩)
  exact ae_all_iff.mpr he

end
end MindFormal.A876FoundationsRepair
