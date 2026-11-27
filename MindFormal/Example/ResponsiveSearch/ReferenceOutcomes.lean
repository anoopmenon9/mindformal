import MindFormal.Example.ResponsiveSearch.References
import MindFormal.Example.ResponsiveSearch.Paths
import MindFormal.Equations.NativeRaceCertificate

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Native returned-stream reference outcomes exported for L70. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The verified delayed reference selects its own first output at zero. -/
theorem reference_first_act
    (select : ℝ → FiniteActionHistory (Fin 3) → Fin 3)
    (hs : Measurable (Function.uncurry select)) (H : ℝ≥0) :
    (((referenceData (1/4) (4/5) select hs).native H false).search 0).event = some (0,1) := by
  let R := referenceData (1/4) (4/5) select hs
  have hz : R.realPath 0 = start (4/5) := by
    apply Subtype.ext
    exact physicalGlobal_state_zero R
  have hg : 0 ≤ R.reads.guards false (R.realPath 0) 1 := by
    rw [hz]
    change 0 ≤ (mind 1 (1/4)).reads.output (physicalReadState 1 (start (4/5)))-((1/4:ℚ):ℝ)
    rw [(score_eq 1 (1/4) _).1]
    norm_num [start,mindActivity,mindValue,physicalReadState]
  obtain ⟨t,ht,he⟩ := native_first_certificate ((R.native H false).search 0) 1
    (L := 0) (U := 0) (by rw [(R.native H false).initial_release]) H.coe_nonneg
    (fun s hs hlt _ ↦ by rw [(R.native H false).initial_release] at hs; linarith)
    hg (by
      intro s hs j hj hq
      have hj' : (mind 1 (1/4)).reads.outputs j = false := by
        fin_cases j <;> norm_num [mind,RationalMind.toInstance,data] at *
      change 0 ≤ (if (mind 1 (1/4)).reads.outputs j then
        R.reads.scores false (R.realPath s) j-((1/4:ℚ):ℝ) else -1) at hq
      rw [hj'] at hq
      norm_num at hq)
  have ht0 : t = 0 := le_antisymm ht.2 ht.1
  subst t
  exact he

/-- Every declared delay is obtained from the reference's own first act,
including the strict-past convention at the entering endpoint. -/
theorem reference_delayed_input (delay : ℝ) (hd : 0 < delay) (loss useful : Bool)
    (t : ℝ) (ht : 0 ≤ t) :
    (referenceData (1/4) (4/5) (delayedSelect delay loss useful)
      (delayedSelect_measurable delay loss useful)).input t =
        presentation (if delay ≤ t then if useful then 1 else 2 else if loss then 1 else 0) := by
  let R := referenceData (1/4) (4/5) (delayedSelect delay loss useful)
    (delayedSelect_measurable delay loss useful)
  rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht,Real.le_coe_toNNReal t⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht]
  have hf : ((R.toFinite t.toNNReal).coupledHistory false).val.val 0 = (0,Sum.inl 1) := by
    rw [ResponsivePerturbation.history_slot,reference_first_act]
    rfl
  change presentation (delayedSelect delay loss useful t (actionPast t _)) = _
  unfold delayedSelect
  dsimp only [actionPast]
  simp only [hf]
  by_cases hp : 0 < t
  · simp [hp]
  · have ht0 : t = 0 := le_antisymm (not_lt.mp hp) ht
    subst t
    simp [emptyActionSlot,not_le.mpr hd]

/-- The useful and competing references have separated activity verdicts
and exact target-return times, with all native focus modes included. -/
theorem reference_outcomes (delay : ℝ) (hd : delay ∈ Icc (1/4:ℝ) (1/2)) (useful : Bool) :
    let R := referenceData (1/4) (4/5) (delayedSelect delay false useful)
      (delayedSelect_measurable delay false useful)
    (∀ t ∈ Icc (0:ℝ) 1, 1/5 < R.target 0 t ↔ useful = true ∧ delay ≤ t) ∧
    (useful = false → ∀ t ∈ Icc (0:ℝ) 1, mindActivity (R.state t) 0 ≤ 24/1000) ∧
    (useful = true → 22/100 < mindActivity (R.state 1) 0) := by
  let R := referenceData (1/4) (4/5) (delayedSelect delay false useful)
    (delayedSelect_measurable delay false useful)
  have hb := reference_box (1/4) (4/5) le_rfl (delayedSelect delay false useful)
    (delayedSelect_measurable delay false useful)
  have hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ c, |R.driver t.toNNReal c| ≤ 1/1000 := by
    intros
    norm_num [R,referenceData]
  have hi (t : ℝ) (ht : 0 ≤ t) : R.input t =
      presentation (if delay ≤ t then if useful then 1 else 2 else 0) :=
    reference_delayed_input delay (by linarith [hd.1]) false useful t ht
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : R.input t ∈ inputRange := by
    rw [hi t ht.1]
    exact presentation_mem _
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (h : R.input t 0 = 0) : R.target 0 t ≤ 1/100 := by
    obtain ⟨hx,hr,hW,_⟩ := box_coefficients (4/5) _ (hb t ht)
    have hh := zero_target 1 (1/4) _ hx hr hW _ _ (hu t ht) (R.pulse_mem t) 0 h
    convert hh using 1
    norm_num [PhysicalGlobalData.target,R,referenceData,mind,EquationInstance.drift,
        RationalMind.toInstance,data]
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (h : R.input t 0 = 4) : 457/785 ≤ R.target 0 t := by
    obtain ⟨hx,hr,hW,_⟩ := box_coefficients (4/5) _ (hb t ht)
    have hh := useful_target 1 (1/4) _ hx hr hW _ _ (hu t ht) (R.pulse_mem t) 0 h
    convert hh using 1
    norm_num [PhysicalGlobalData.target,R,referenceData,mind,EquationInstance.drift,
        RationalMind.toInstance,data]
  refine ⟨?_,?_,?_⟩
  · intro t ht
    by_cases hh : useful = true ∧ delay ≤ t
    · have hv := hp t ht (by rw [hi t ht.1]; simp [hh.1,hh.2,presentation])
      exact ⟨fun _ ↦ hh,fun _ ↦ by linarith⟩
    · have hv := hz t ht (by rw [hi t ht.1]; by_cases hh' : delay ≤ t <;>
          simp_all [presentation])
      exact ⟨fun hh' ↦ False.elim (by linarith),fun hh' ↦ False.elim (hh hh')⟩
  · intro h t ht
    apply no_hit_prefix R (4/5) (physicalGlobal_state_zero R) hn t ht
    intro s hs
    apply hz s ⟨hs.1,hs.2.trans ht.2⟩
    rw [hi s hs.1]
    by_cases hh : delay ≤ s <;> simp [h,hh,presentation]
  · intro h
    apply useful_hit R 1 (1/4) rfl hn
    intro t ht
    have hh := hp t ⟨by linarith [ht.1],ht.2⟩ (by
      rw [hi t (by linarith [ht.1])]
      simp [h,hd.2.trans ht.1,presentation])
    linarith

end
end MindFormal.ResponsiveSearch
