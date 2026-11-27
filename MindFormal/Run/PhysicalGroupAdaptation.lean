import MindFormal.Run.PhysicalGroupGlobal
import MindFormal.Run.PhysicalGroupMeasurability
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- Primitive starts, drivers, prescribed joint-world inputs and native
reads produce measurable finite group paths and records. The ambient sigma
algebra is arbitrary and may be the information available at the horizon. -/
theorem physicalGroupGlobal_finite_measurable (G : Ω → PhysicalGroupGlobalData A N n T Λ)
    (d : (a : A) → MindDriftData (Fin (N a)) (n a) (T a) (Λ a))
    (hd : ∀ a, PhysicalCoefficientRegularity (d a))
    (hdata : ∀ z a, (G z).data a = d a) (H : ℝ≥0)
    (hs : ∀ a, Measurable (fun z ↦ ((G z).start a).val))
    (hw : ∀ a, Measurable (fun z ↦ (((G z).toFinite H).member a).driver))
    (hu : ∀ a, Measurable (fun p :
      (Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) × HorizonTime (H : ℝ) ↦
        (G p.1.1).read p.2 (fun b ↦ actionPast p.2 (p.1.2 (b, false)).val) a))
    (R : (a : A) → PhysicalNativeReads (N a) (n a) (T a))
    (hr : ∀ z a, (G z).reads a = R a)
    (pause : A → Bool → ℝ) (hp : ∀ a c, 0 < pause a c)
    (hpa : ∀ z a, (G z).pause a = pause a) :
    Measurable (fun z ↦ ((G z).toFinite H).history) ∧
      ∀ a, Measurable (fun z ↦ ((G z).toFinite H).path a) := by
  have hf := physical_group_response_measurable (fun z ↦ (G z).toFinite H)
    H.property d hd hdata hs hw
    (fun a ↦ by simpa only [PhysicalGroupGlobalData.toFinite, hpa] using
      (measurable_const (a := pause a true) : Measurable (fun _ : Ω ↦ pause a true))) hu
  apply physical_group_constructed_measurable (fun z ↦ (G z).toFinite H) hf
  exact physical_group_prescribed_records_measurable (fun z ↦ (G z).toFinite H)
    H.property (fun c ↦ pause c.1 c.2) (fun c ↦ hp c.1 c.2)
    (fun c ↦ (R c.1).guards c.2) (fun c ↦ (R c.1).scores c.2)
    (fun z c ↦ congrFun (hpa z c.1) c.2)
    (fun z c ↦ congrArg (fun r : PhysicalNativeReads (N c.1) (n c.1) (T c.1) ↦
      r.guards (Λ := Λ c.1) c.2) (hr z c.1))
    (fun z c ↦ congrArg (fun r : PhysicalNativeReads (N c.1) (n c.1) (T c.1) ↦
      ⇑(r.scores (Λ := Λ c.1) c.2)) (hr z c.1)) hf

/-- The finite constructed group uses only information available at its
horizon. Hypotheses concern primitive coefficients, starts, adapted drivers,
and joint prescribed-world information; none concern an endogenous run. -/
theorem physicalGroupGlobal_finite_adapted (G : Ω → PhysicalGroupGlobalData A N n T Λ)
    (F : Filtration ℝ≥0 mΩ)
    (d : (a : A) → MindDriftData (Fin (N a)) (n a) (T a) (Λ a))
    (hd : ∀ a, PhysicalCoefficientRegularity (d a))
    (hdata : ∀ z a, (G z).data a = d a)
    (hs : ∀ a, Measurable[F 0] (fun z ↦ ((G z).start a).val))
    (hw : ∀ a, Adapted F (fun t z ↦ (G z).driver a t))
    (hu : ∀ H : ℝ≥0, ∀ a, Measurable[((F H).prod (inferInstance : MeasurableSpace
      (FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)))).prod
      (inferInstance : MeasurableSpace (HorizonTime (H : ℝ)))]
      (fun p : (Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) ×
        HorizonTime (H : ℝ) ↦
        (G p.1.1).read p.2 (fun b ↦ actionPast p.2 (p.1.2 (b, false)).val) a))
    (R : (a : A) → PhysicalNativeReads (N a) (n a) (T a))
    (hr : ∀ z a, (G z).reads a = R a)
    (pause : A → Bool → ℝ) (hp : ∀ a c, 0 < pause a c)
    (hpa : ∀ z a, (G z).pause a = pause a) :
    ∀ H : ℝ≥0, Measurable[F H] (fun z ↦ ((G z).toFinite H).history) ∧
      ∀ a, Measurable[F H] (fun z ↦ ((G z).toFinite H).path a) := by
  intro H
  have hsH a := (hs a).mono (F.mono (show (0 : ℝ≥0) ≤ H from bot_le)) le_rfl
  let : MeasurableSpace Ω := F H
  have hwH a : Measurable (fun z ↦ (((G z).toFinite H).member a).driver) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (hw a ⟨t, t.property.1⟩).mono (F.mono t.property.2) le_rfl
  exact physicalGroupGlobal_finite_measurable G d hd hdata H hsH hwH (hu H) R hr pause hp hpa

/-- Horizon compatibility turns finite information into adaptation of each
member's global continuous physical path. -/
theorem physicalGroupGlobal_path_adapted (G : Ω → PhysicalGroupGlobalData A N n T Λ)
    (F : Filtration ℝ≥0 mΩ)
    (hf : ∀ H : ℝ≥0, ∀ a, Measurable[F H] (fun z ↦ ((G z).toFinite H).path a)) (a : A) :
    Adapted F (fun t z ↦ (G z).path a t) := by
  intro t
  convert (ContinuousMap.measurable_eval ⟨t, t.property, le_rfl⟩).comp (hf t a) using 1
  funext z
  exact physicalGroupGlobal_path_eq (G z) t t le_rfl a

/-- Group: the true global event time, with infinity for a permanently
absent event. It is not the finite-horizon H+1 sentinel. -/
def PhysicalGroupGlobalData.hitTime (G : PhysicalGroupGlobalData A N n T Λ)
    (c : A × Bool) (j : ℕ) : WithTop ℝ≥0 :=
  (G.event c j).elim ⊤ (fun p ↦ WithTop.some p.1.toNNReal)

/-- Group, additive global stopping criterion: an actual native
global event occurs by H exactly when its finite native slot at H is occupied.
Primitive PhysicalGlobalData alone suffice; the record comparison is proved,
not assumed, and absence is represented by infinity. -/
theorem physicalGroupGlobal_hitTime_le (G : PhysicalGroupGlobalData A N n T Λ)
    (H : ℝ≥0) (c : A × Bool) (j : ℕ) :
    G.hitTime c j ≤ H ↔ G.finiteEvent H c j ≠ none := by
  rw [physicalGroupGlobal_event_eq]
  cases he : G.event c j with
  | none =>
    simpa only [PhysicalGroupGlobalData.hitTime, he, Option.elim, censorNativeEvent,
      ne_eq, not_true_eq_false, iff_false] using (WithTop.not_top_le_coe (a := H))
  | some p =>
    simp only [PhysicalGroupGlobalData.hitTime, he, Option.elim, censorNativeEvent]
    rw [WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe]
    split_ifs <;> simp_all

/-- Group, additive stopping times: if the constructed native
record prefixes are F_H-measurable, every global focus/action event time is a
stopping time for F. physicalGroupGlobal_finite_adapted derives the record premise
from primitive data; this theorem derives the stopping sets by exact finite
censoring. No first-hit stopping theorem or stopping-time conclusion is assumed. -/
theorem physicalGroupGlobal_hitTime_stopping (G : Ω → PhysicalGroupGlobalData A N n T Λ)
    (F : Filtration ℝ≥0 mΩ)
    (hh : ∀ H : ℝ≥0, Measurable[F H] (fun z ↦ ((G z).toFinite H).history))
    (c : A × Bool) (j : ℕ) : IsStoppingTime F (fun z ↦ (G z).hitTime c j) := by
  intro H
  let : MeasurableSpace Ω := F H
  have hm : Measurable (fun z ↦
      (((G z).toFinite H).history c).val.val j) :=
    (measurable_pi_apply j).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply c).comp (hh H))))
  have ht := historySlotTime_measurable (H : ℝ) |>.comp hm
  convert measurableSet_le ht (measurable_const (a := (H : ℝ))) using 1
  ext z
  change (G z).hitTime c j ≤ H ↔
    historySlotTime H ((((G z).toFinite H).history c).val.val j) ≤ H
  rw [physicalGroupGlobal_hitTime_le]
  have he := (physical_group_solution ((G z).toFinite H) c.1).2 c.2
  change (G z).finiteEvent H c j ≠ none ↔
    historySlotTime H ((((G z).toFinite H).history c).val.val j) ≤ H
  rw [he, native_history_slot_time]
  cases hf : (G z).finiteEvent H c j with
  | none =>
    change none ≠ none ↔ ((G z).finiteEvent H c j).elim ((H : ℝ)+1) Prod.fst ≤ (H : ℝ)
    rw [hf]
    simp [Option.elim]
  | some p =>
    have hp := (((G z).toFinite H).observe ((G z).toFinite H).path c).search j
      |>.attained p.1 p.2 hf |>.2.1
    change some p ≠ none ↔ ((G z).finiteEvent H c j).elim ((H : ℝ)+1) Prod.fst ≤ (H : ℝ)
    rw [hf]
    simpa using hp



end
end MindFormal
