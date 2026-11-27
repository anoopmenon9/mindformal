import MindFormal.Run.GroupStopping
import MindFormal.Run.StatePieces
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- The complete group clock record at a smaller horizon is the larger
record censored there. The equality retains endpoint events and their marks. -/
theorem physicalGroup_history_censor (G : PhysicalGroupGlobalData A N n T Λ)
    {s H : ℝ≥0} (hs : s ≤ H) (c : A × Bool) :
    ((G.toFinite s).history c).val =
      censorHistory (s : WithTop ℝ≥0) ((G.toFinite H).history c).val := by
  apply Subtype.ext
  funext j
  rw [(physical_group_solution (G.toFinite s) c.1).2 c.2,
    (physical_group_solution (G.toFinite H) c.1).2 c.2, censorHistory_val]
  have ho (K : ℝ≥0) :
      ((G.toFinite K).single (G.toFinite K).history c.1).observe
        ((G.toFinite K).path c.1) c.2 = (G.toFinite K).observe (G.toFinite K).path c := rfl
  rw [ho s, ho H]
  let encode (q : Option (ℝ × Fin (N c.1))) : ActionSlot (Fin (N c.1)) :=
    match q with | none => emptyActionSlot _ | some p => (p.1, Sum.inl p.2)
  have hv (K : ℝ≥0) : encode (G.finiteEvent K c j) =
      (nativeActionHistory ((G.toFinite K).observe (G.toFinite K).path c)).val j := by
    unfold encode PhysicalGroupGlobalData.finiteEvent nativeActionHistory
    dsimp only
    cases (((G.toFinite K).observe (G.toFinite K).path c).search j).event <;> rfl
  erw [← hv s, ← hv H]
  rw [physicalGroupGlobal_event_censor G s H hs]
  cases he : G.finiteEvent H c j with
  | none =>
    change emptyActionSlot _ = if slotTime (emptyActionSlot _) ≤ _ then _ else _
    split_ifs <;> rfl
  | some p =>
    change (match censorNativeEvent s (some p) with
      | none => emptyActionSlot _ | some q => (q.1, Sum.inl q.2)) =
      if slotTime (p.1, Sum.inl p.2) ≤ (s : WithTop ℝ≥0)
        then (p.1, Sum.inl p.2) else emptyActionSlot _
    simp only [censorNativeEvent, slotTime, WithTop.coe_le_coe,
      Real.toNNReal_le_iff_le_coe]
    split_ifs <;> rfl

/-- Actual full clock prefixes are progressive, including both clocks
and all members. The proof uses the constructed finite record at H and joint
measurable censoring, rather than a supplied record-progressiveness premise. -/
theorem admittedGroup_history_progressive (E : AdmittedGroup Ω A N n T Λ J) :
    IsProgressive E.ground.filtration
      (fun t ω ↦ ((E.data.globalData ω).toFinite t).history) := by
  intro H
  let G := E.data.globalData
  have hh := (physicalGroup_adapted_stopping E.data).2.1 H
  let : MeasurableSpace Ω := E.ground.filtration H
  refine measurable_pi_iff.mpr fun c ↦ ?_
  have hc : Measurable (fun p : Iic H × Ω ↦
      censorHistory (p.1.val : WithTop ℝ≥0)
        (((G p.2).toFinite H).history c).val) := measurable_censorHistory.comp
    ((measurable_subtype_coe.comp measurable_fst).withTop_coe.prodMk
      (measurable_subtype_coe.comp (((measurable_pi_apply c).comp hh).comp measurable_snd)))
  convert hc.subtype_mk (h :=
    fun p ↦ censorHistory_chronological _ (((G p.2).toFinite H).history c).property) using 1
  funext p
  apply Subtype.ext
  exact physicalGroup_history_censor (G p.2) p.1.property c

/-- Both complete native histories, hence the read history and pending
focus windows, are known at any finite encounter. No fresh empty-clock run
has been substituted for the actual retained record. -/
theorem admittedGroup_stopped_history (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace]
      (fun ω ↦ ((E.data.globalData ω).toFinite (τ ω)).history) := by
  let (c : A × Bool) : TopologicalSpace.PseudoMetrizableSpace
      (FiniteActionHistory (Fin (N c.1))) := TopologicalSpace.PseudoMetrizableSpace.subtype _
  let (c : A × Bool) : TopologicalSpace.PseudoMetrizableSpace
      {h : FiniteActionHistory (Fin (N c.1)) // ChronologicalHistory h} :=
    TopologicalSpace.PseudoMetrizableSpace.subtype _
  let (c : A × Bool) : BorelSpace
      {h : FiniteActionHistory (Fin (N c.1)) // ChronologicalHistory h} :=
    Subtype.borelSpace _
  have hp : IsStronglyProgressive E.ground.filtration
      (fun t ω ↦ ((E.data.globalData ω).toFinite t).history) :=
    fun H ↦ (admittedGroup_history_progressive E H).stronglyMeasurable
  exact measurable_stoppedValue hp hτ

/-- Retain every member's continuous physical past, held constant after
the encounter. This supplies all continuous read-history information; it does
not encode unobserved future world randomness. -/
def AdmittedGroup.retainedPath (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (ω : Ω) (a : A) (s : ℝ≥0) :
    PhysicalState (N a) (n a) (T a) (Λ a) :=
  (E.data.globalData ω).path a (min (τ ω) s)

/-- The entire retained physical past is measurable at the encounter,
not merely the states at the endpoint. -/
theorem admittedGroup_retainedPath_measurable (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (E.retainedPath τ) := by
  have hm a s : Measurable[hτ.measurableSpace] (fun ω ↦ E.retainedPath τ ω a s) := by
    have hp := ((physicalGroup_adapted_stopping E.data).1 a).stronglyAdapted
      |>.isStronglyProgressive_of_continuous (fun ω ↦ (E.data.globalData ω).path a |>.continuous)
    have hs : IsStronglyProgressive E.ground.filtration
        (fun t ω ↦ (E.data.globalData ω).path a (min t s)) := by
      apply StronglyAdapted.isStronglyProgressive_of_continuous
      · intro t
        exact (hp.stronglyAdapted (min t s)).mono (E.ground.filtration.mono (min_le_left _ _))
      · intro ω
        exact ((E.data.globalData ω).path a).continuous.comp (continuous_id.min continuous_const)
    exact measurable_stoppedValue hs hτ
  let X := E.retainedPath τ
  change Measurable[hτ.measurableSpace] X
  let : MeasurableSpace Ω := hτ.measurableSpace
  exact Measurable.of_eval (fun a ↦ Measurable.of_eval (hm a))

end
end MindFormal
