import MindFormal.Run.PhysicalGlobalPath
import MindFormal.Run.PhysicalSolverMeasurability
import MindFormal.Equations.NativeReads
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ}
    {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12, constant-additive finite information: primitive global physical
data with fixed regular coefficients/IV/V reads/positive pauses, measurable
start and finite driver, and joint input measurability only on [0,H] produce
measurable native coupled paths and records there. The parameter sigma algebra
is arbitrary, so it may be the information available at H. Supremum-norm Borel
path spaces are used; no future world input or measurable solver is assumed. -/
theorem physicalGlobal_finite_measurable (G : Ω → PhysicalGlobalData N n T Λ)
    (d : MindDriftData (Fin N) n T Λ) (hd : PhysicalCoefficientRegularity d)
    (hdata : ∀ z, (G z).data = d) (H : ℝ≥0)
    (hs : Measurable (fun z ↦ (G z).start.val))
    (hw : Measurable (fun z ↦ ((G z).toFinite H).driver))
    (hu : Measurable (fun p :
      (Ω × {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) × HorizonTime (H : ℝ) ↦
        (G p.1.1).read p.2 (actionPast p.2 p.1.2.val)))
    (R : PhysicalNativeReads N n T) (hr : ∀ z, (G z).reads = R)
    (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c) (hpa : ∀ z, (G z).pause = pause) :
    Measurable (fun z ↦ ((G z).toFinite H).coupledHistory) ∧
      Measurable (fun z ↦ ((G z).toFinite H).coupledPath) := by
  apply physical_coupled_measurable (fun z ↦ (G z).toFinite H) H.property pause hp
    R.guards R.scores (fun z c ↦ congrFun (hpa z) c)
    (fun z c ↦ congrArg (fun r : PhysicalNativeReads N n T ↦ r.guards (Λ := Λ) c) (hr z))
    (fun z c ↦ congrArg (fun r : PhysicalNativeReads N n T ↦ ⇑(r.scores (Λ := Λ) c)) (hr z))
  apply physical_response_measurable_horizon (fun z ↦ (G z).toFinite H) d hd hdata
    H.property hs hw ?_ ?_
  · change Measurable (fun z ↦ (G z).pause true)
    simpa only [hpa] using (measurable_const (a := pause true) :
      Measurable (fun _ : Ω ↦ pause true))
  · convert hu using 1
    funext p
    exact congrArg (fun t ↦ (G p.1.1).read t (actionPast t p.1.2.val))
      (max_eq_left p.2.property.1)

/-- 02.12, constant-additive adapted native construction: primitive global
physical data have fixed regular coefficients/continuous IV/V reads/positive
pauses, an F0-measurable start, an adapted continuous driver, and prescribed
world inputs jointly measurable in valid history and [0,H] with respect to
F_H for every H. Then the entire constructed finite path and both native
record prefixes are F_H-measurable. No event time, coupled path or endogenous
history adaptation is assumed, and no right-continuity assumption is needed. -/
theorem physicalGlobal_finite_adapted (G : Ω → PhysicalGlobalData N n T Λ)
    (F : Filtration ℝ≥0 mΩ)
    (d : MindDriftData (Fin N) n T Λ) (hd : PhysicalCoefficientRegularity d)
    (hdata : ∀ z, (G z).data = d)
    (hs : Measurable[F 0] (fun z ↦ (G z).start.val))
    (hw : Adapted F (fun t z ↦ (G z).driver t))
    (hu : ∀ H : ℝ≥0, Measurable[((F H).prod (inferInstance : MeasurableSpace
      {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})).prod
      (inferInstance : MeasurableSpace (HorizonTime (H : ℝ)))]
      (fun p : (Ω × {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) ×
        HorizonTime (H : ℝ) ↦ (G p.1.1).read p.2 (actionPast p.2 p.1.2.val)))
    (R : PhysicalNativeReads N n T) (hr : ∀ z, (G z).reads = R)
    (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c) (hpa : ∀ z, (G z).pause = pause) :
    ∀ H : ℝ≥0, Measurable[F H] (fun z ↦ ((G z).toFinite H).coupledHistory) ∧
      Measurable[F H] (fun z ↦ ((G z).toFinite H).coupledPath) := by
  intro H
  have hsH := hs.mono (F.mono (show (0 : ℝ≥0) ≤ H from bot_le)) le_rfl
  let : MeasurableSpace Ω := F H
  have hwH : Measurable (fun z ↦ ((G z).toFinite H).driver) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (hw ⟨t, t.property.1⟩).mono (F.mono t.property.2) le_rfl
  exact physicalGlobal_finite_measurable G d hd hdata H hsH hwH (hu H) R hr pause hp hpa

/-- 02.12, constant-additive adapted global state: if the actual finite
constructed paths are F_H-measurable, the already constructed global continuous
state is adapted. The physical-data theorem physicalGlobal_finite_adapted
derives this premise from start, driver and progressive world information.
Global evaluation equals the endpoint of the finite path, so future driver
or record information is not needed. -/
theorem physicalGlobal_path_adapted (G : Ω → PhysicalGlobalData N n T Λ)
    (F : Filtration ℝ≥0 mΩ)
    (hf : ∀ H : ℝ≥0, Measurable[F H] (fun z ↦ ((G z).toFinite H).coupledPath)) :
    Adapted F (fun t z ↦ (G z).path t) := by
  intro t
  convert (ContinuousMap.measurable_eval ⟨t, t.property, le_rfl⟩).comp (hf t) using 1
  funext z
  exact physicalGlobal_path_eq (G z) t t le_rfl

/-- 02.12: the true global event time, with infinity for a permanently
absent event. It is not the finite-horizon H+1 sentinel. -/
def PhysicalGlobalData.hitTime (G : PhysicalGlobalData N n T Λ)
    (c : Bool) (j : ℕ) : WithTop ℝ≥0 :=
  (G.event c j).elim ⊤ (fun p ↦ WithTop.some p.1.toNNReal)

/-- 02.12, constant-additive global stopping criterion: an actual native
global event occurs by H exactly when its finite native slot at H is occupied.
Primitive PhysicalGlobalData alone suffice; the record comparison is proved,
not assumed, and absence is represented by infinity. -/
theorem physicalGlobal_hitTime_le (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (c : Bool) (j : ℕ) :
    G.hitTime c j ≤ H ↔ G.finiteEvent H c j ≠ none := by
  rw [physicalGlobal_event_eq]
  cases he : G.event c j with
  | none =>
    simpa only [PhysicalGlobalData.hitTime, he, Option.elim, censorNativeEvent,
      ne_eq, not_true_eq_false, iff_false] using (WithTop.not_top_le_coe (a := H))
  | some p =>
    simp only [PhysicalGlobalData.hitTime, he, Option.elim, censorNativeEvent]
    rw [WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe]
    split_ifs <;> simp_all

/-- 02.12, constant-additive stopping times: if the constructed native
record prefixes are F_H-measurable, every global focus/action event time is a
stopping time for F. physicalGlobal_finite_adapted derives the record premise
from primitive data; this theorem derives the stopping sets by exact finite
censoring. No first-hit stopping theorem or stopping-time conclusion is assumed. -/
theorem physicalGlobal_hitTime_stopping (G : Ω → PhysicalGlobalData N n T Λ)
    (F : Filtration ℝ≥0 mΩ)
    (hh : ∀ H : ℝ≥0, Measurable[F H] (fun z ↦ ((G z).toFinite H).coupledHistory))
    (c : Bool) (j : ℕ) : IsStoppingTime F (fun z ↦ (G z).hitTime c j) := by
  intro H
  let : MeasurableSpace Ω := F H
  have hm : Measurable (fun z ↦
      (((G z).toFinite H).coupledHistory c).val.val j) :=
    (measurable_pi_apply j).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply c).comp (hh H))))
  have ht := historySlotTime_measurable (H : ℝ) |>.comp hm
  convert measurableSet_le ht (measurable_const (a := (H : ℝ))) using 1
  ext z
  change (G z).hitTime c j ≤ H ↔
    historySlotTime H ((((G z).toFinite H).coupledHistory c).val.val j) ≤ H
  rw [physicalGlobal_hitTime_le]
  have he := (physical_coupled_solution ((G z).toFinite H)).2 c
  change (G z).finiteEvent H c j ≠ none ↔
    historySlotTime H ((((G z).toFinite H).coupledHistory c).val.val j) ≤ H
  rw [he, native_history_slot_time]
  cases hf : (G z).finiteEvent H c j with
  | none =>
    change none ≠ none ↔ ((G z).finiteEvent H c j).elim ((H : ℝ)+1) Prod.fst ≤ (H : ℝ)
    rw [hf]
    simp [Option.elim]
  | some p =>
    have hp := (((G z).toFinite H).observe ((G z).toFinite H).coupledPath c).search j
      |>.attained p.1 p.2 hf |>.2.1
    change some p ≠ none ↔ ((G z).finiteEvent H c j).elim ((H : ℝ)+1) Prod.fst ≤ (H : ℝ)
    rw [hf]
    simpa using hp


/-- 02.12, constant-additive primitive-data adaptation: fixed regular
coefficients, fixed continuous IV/V reads and positive pauses, an F0-measurable
physical start, an adapted continuous zero-start trace-free driver, and a
history-joint progressive nonnegative locally bounded world imply an adapted
continuous global state, adapted native record prefixes, progressive state,
Borel-measurable global path and stopping times for every native event. All
solver, coupled-map and censoring premises are discharged by the construction.
The compact finite path spaces use supremum-norm Borel structures throughout. -/
theorem physicalGlobal_adapted_stopping (G : Ω → PhysicalGlobalData N n T Λ)
    (F : Filtration ℝ≥0 mΩ)
    (d : MindDriftData (Fin N) n T Λ) (hd : PhysicalCoefficientRegularity d)
    (hdata : ∀ z, (G z).data = d)
    (hs : Measurable[F 0] (fun z ↦ (G z).start.val))
    (hw : Adapted F (fun t z ↦ (G z).driver t))
    (hu : ∀ H : ℝ≥0, Measurable[((F H).prod (inferInstance : MeasurableSpace
      {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})).prod
      (inferInstance : MeasurableSpace (HorizonTime (H : ℝ)))]
      (fun p : (Ω × {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) ×
        HorizonTime (H : ℝ) ↦ (G p.1.1).read p.2 (actionPast p.2 p.1.2.val)))
    (R : PhysicalNativeReads N n T) (hr : ∀ z, (G z).reads = R)
    (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c) (hpa : ∀ z, (G z).pause = pause) :
    Adapted F (fun t z ↦ (G z).path t) ∧
      Adapted F (fun H z ↦ ((G z).toFinite H).coupledHistory) ∧
      IsProgressive F (fun t z ↦ (G z).path t) ∧
      Measurable (fun z ↦ (G z).path) ∧
      ∀ c j, IsStoppingTime F (fun z ↦ (G z).hitTime c j) := by
  have hf := physicalGlobal_finite_adapted G F d hd hdata hs hw hu R hr pause hp hpa
  have ha := physicalGlobal_path_adapted G F (fun H ↦ (hf H).2)
  refine ⟨ha, fun H ↦ (hf H).1, ?_, ?_, ?_⟩
  · exact (ha.stronglyAdapted.isStronglyProgressive_of_continuous
      (fun z ↦ (G z).path.continuous)).isProgressive
  · exact ContinuousMap.measurable_iff_eval.mpr
      (fun t ↦ (ha t).mono (F.le t) le_rfl)
  · exact physicalGlobal_hitTime_stopping G F (fun H ↦ (hf H).1)

/-- 02.12, constant-additive world information: the exact CausalWorldHyp
history-progressive assumption supplies the compact-time joint input used by
the primitive-data solver and native adaptation theorem, for every horizon.
The arbitrary measure and filtration are the same as the world's; histories
are chronological and the strict-past operation is retained. No endogenous
history adaptation is an input to this change of parameter order. -/
theorem causalWorld_compact_input_measurable (μ : Measure Ω)
    (F : Filtration ℝ≥0 mΩ)
    (world : ℝ → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ)
    (hw : CausalWorldHyp μ F world) (H : ℝ≥0) :
    Measurable[((F H).prod (inferInstance : MeasurableSpace
      {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})).prod
      (inferInstance : MeasurableSpace (HorizonTime (H : ℝ)))]
      (fun p : (Ω × {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) ×
        HorizonTime (H : ℝ) ↦ strictPastInput world p.2 p.1.2.val p.1.1) := by
  have hprog := hw.history_progressive H
  let : MeasurableSpace Ω := F H
  let embed : HorizonTime (H : ℝ) → Iic H := fun t ↦ ⟨⟨t, t.property.1⟩, t.property.2⟩
  have hm : Measurable embed := (measurable_subtype_coe.subtype_mk).subtype_mk
  exact hprog.comp
    (((hm.comp measurable_snd).prodMk measurable_fst.snd).prodMk measurable_fst.fst)

end
end MindFormal
