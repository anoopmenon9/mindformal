import MindFormal.Example.A705SupportPrograms.SharedAct
import MindFormal.Example.A705SupportPrograms.SharedCaps
import MindFormal.Example.A705SupportPrograms.SharedDecode
import MindFormal.Example.A705SupportPrograms.SharedNoise

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.16's gate induction on the shared completion: on the original tube (every innovation within
`1/2000` through `49.25`), for every runtime input `x < 512`, each of the 197 gates presents the
reference operands, every act in its aperture carries a label decoding to the reference NOR, and
the record's stored bit of the last gate is the program's answer. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

open A617PaperConsumers.Formation (Billed billedRow valueRow ValueRows port)

/-! The store's decoding from a record. -/

theorem decodeGate_congr {v v' : View} (j : Fin 197)
    (h : ∀ s, (v s).1 = j.castSucc ∨ (v' s).1 = j.castSucc → v s = v' s) :
    decodeGate v j = decodeGate v' j := by
  unfold decodeGate
  have hl : ((List.finRange slotCount).filterMap fun s ↦
      if (v s).1 = j.castSucc then (v s).2.getLeft? else none) =
      ((List.finRange slotCount).filterMap fun s ↦
      if (v' s).1 = j.castSucc then (v' s).2.getLeft? else none) := by
    apply List.filterMap_congr
    intro s _
    by_cases h1 : (v s).1 = j.castSucc
    · rw [h s (Or.inl h1)]
    · by_cases h2 : (v' s).1 = j.castSucc
      · rw [h s (Or.inr h2)]
      · rw [ite_eq_right h1, ite_eq_right h2]
  rw [hl]

theorem apertureOf_zero : apertureOf 0 = 197 := by
  unfold apertureOf
  apply firstWindow_none
  intro w hw
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hw
  intro hk
  have := hk.1
  have hk0 : (0 : ℝ) ≤ (k.val : ℝ) / 4 := by positivity
  linarith

/-- After aperture `j` closes, the strict-past record decodes gate `j` as the whole record does. -/
theorem past_decode (h : FiniteActionHistory (Fin 6)) (j : Fin 197) {t : ℝ}
    (ht : ((j.val : ℝ) + 1) / 4 ≤ t) :
    decodeGate (view (actionPast t h)) j = decodeGate (view h) j := by
  apply decodeGate_congr
  intro s hs
  unfold view actionPast at hs ⊢
  dsimp only at hs ⊢
  by_cases hlt : (h.val s).1 < t
  · rw [ite_eq_left hlt]
  · exfalso
    rw [ite_eq_right hlt] at hs
    rcases hs with hs | hs
    · simp only [emptyActionSlot] at hs
      rw [apertureOf_zero] at hs
      have := congrArg Fin.val hs
      simp at this
      omega
    · have hm := apertureOf_mem hs
      linarith [hm.2]

/-- If every recorded act in aperture `j` has property `P` and some act lies there, the stored bit
decodes a label with `P`. -/
theorem decode_of_acts (h : FiniteActionHistory (Fin 6)) (j : Fin 197) (P : Fin 6 → Prop)
    (hall : ∀ s : Fin slotCount, ∀ c, (h.val s).2 = Sum.inl c →
      apertureOf (h.val s).1 = j.castSucc → P c)
    (hex : ∃ s : Fin slotCount, ∃ c, (h.val s).2 = Sum.inl c ∧ apertureOf (h.val s).1 = j.castSucc) :
    ∃ c, P c ∧ decodeGate (view h) j = (c == 2) := by
  let L := (List.finRange slotCount).filterMap fun s ↦
    if (view h s).1 = j.castSucc then (view h s).2.getLeft? else none
  have hmem : ∀ c ∈ L, P c := by
    intro c hc
    obtain ⟨s, -, hs⟩ := List.mem_filterMap.mp hc
    unfold view at hs
    dsimp only at hs
    by_cases ha : apertureOf (h.val s).1 = j.castSucc
    · rw [ite_eq_left ha] at hs
      rcases hl : (h.val s).2 with c' | u
      · rw [hl] at hs
        simp only [Sum.getLeft?_inl, Option.some.injEq] at hs
        subst hs
        exact hall s c' hl ha
      · rw [hl] at hs; simp at hs
    · rw [ite_eq_right ha] at hs; cases hs
  obtain ⟨s, c, hc, ha⟩ := hex
  have hne : L ≠ [] := by
    intro hL
    have : c ∈ L := List.mem_filterMap.mpr ⟨s, List.mem_finRange s, by
      unfold view; dsimp only; rw [ite_eq_left ha, hc]; rfl⟩
    rw [hL] at this; cases this
  obtain ⟨c', hc'⟩ : ∃ c', L.getLast? = some c' := by
    cases hL : L.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hL) hne
    | some c' => exact ⟨c', rfl⟩
  refine ⟨c', hmem c' (List.mem_of_getLast? hc'), ?_⟩
  unfold decodeGate
  change (match L.getLast? with | some c => c == 2 | none => false) = _
  rw [hc']

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)

/-- The store's record of the run. -/
def runRecord (x : ℕ) (ω : Ω) : FiniteActionHistory (Fin 6) :=
  ((((runtimeExperiment B hB x).supportHistory ω).toFinite runHorizon).coupledHistory false).val

/-- The answer the run's record holds: the stored bit of the last gate. -/
def runAnswer (x : ℕ) (ω : Ω) : Bool := decodeGate (view (runRecord B hB x ω)) 196

theorem runAnswer_measurable (x : ℕ) : Measurable (runAnswer B hB x) := by
  have hm := (physicalBrownian_adapted_stopping
    (runtimeExperiment B hB x).own.data.toPhysicalNoiseData).2.1 runHorizon
  have hh : Measurable (runRecord B hB x) :=
    (measurable_subtype_coe.comp ((measurable_pi_apply false).comp hm)).mono
      ((runtimeExperiment B hB x).ground.filtration.le runHorizon) le_rfl
  exact (measurable_of_finite (fun v : View ↦ decodeGate v 196)).comp (view_measurable.comp hh)

variable {x : ℕ} (hx : x < 512) {ω : Ω}
  (hgood : (runtimeExperiment B hB x).own.data.toPhysicalNoiseData.Good ω)
  (htube : ∀ r ∈ Icc (0 : ℝ) runHorizon, ∀ d : Billed,
    |((runtimeExperiment B hB x).supportHistory ω).driver r.toNNReal (billedRow d)| ≤ 1 / 2000)

local notation "G" => StateExperiment.supportHistory (runtimeExperiment B hB x) ω

theorem run_pause : (G).pause false = 1 / 5 := by
  change (mind amplitude).pause false = _
  norm_num [mind, base, A617PaperConsumers.Formation.base, RationalMind.toInstance]

theorem run_start : (G).state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val := by
  rw [physicalGlobal_state_zero]; rfl

theorem run_slot (s : ℕ) : (runRecord B hB x ω).val s =
    match (((G).native runHorizon false).search s).event with
    | none => emptyActionSlot (Fin 6)
    | some p => (p.1, Sum.inl p.2) := by
  have hh := (runtimeExperiment B hB x).support_record_eq runHorizon false s ω
  change (runRecord B hB x ω).val s = _ at hh
  rw [hh]
  rcases he : (((G).native runHorizon false).search s).event with _ | p
  · rfl
  · rfl

include hgood in
theorem run_input {t : ℝ} (ht : t ∈ Icc (0 : ℝ) runHorizon) :
    (G).input t = storeMenu x (gateOf t) (view (actionPast t (runRecord B hB x ω))) :=
  runtime_input B hB x ω hgood t ht

theorem storeMenu_ports (x : ℕ) (k : Fin 198) (v : View) (b : Fin 2) : storeMenu x k v (port b) = 0 := by
  unfold storeMenu
  fin_cases b <;> simp [port]

include hgood htube in
theorem run_caps {t : ℝ} (ht : t ∈ Icc (0 : ℝ) runHorizon) (i : Fin 6) :
    ((G).x t i ≤ 901 / 1000 ∧ (G).r t i () ≤ 901 / 1000) ∧ ∀ b, |(G).v t i b ()| ≤ 1 / 1000 := by
  have hξx r (hr : r ∈ Icc 0 t) i : |(G).driver r.toNNReal (.inr (.inl i))| ≤ 1 / 2000 :=
    htube r ⟨hr.1, hr.2.trans ht.2⟩ (.inr (.inl i))
  have hξv r (hr : r ∈ Icc 0 t) (a : ValueRows) : |(G).driver r.toNNReal (valueRow a)| ≤ 1 / 2000 :=
    htube r ⟨hr.1, hr.2.trans ht.2⟩ (.inr (.inr a))
  have hc := activity_trace_caps (G) rfl (run_start B hB) (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    (X := 901 / 1000) (by norm_num) hξx t ⟨ht.1, le_rfl⟩ i
  refine ⟨⟨hc.1.2, hc.2.2⟩, value_caps (G) rfl (run_start B hB) ht.1
    (by have := ht.2; change t ≤ ((197 / 4 : ℝ≥0) : ℝ) at this; norm_num at this ⊢; linarith)
    (fun r hr b ↦ by
      rw [run_input B hB hgood ⟨hr.1.le, hr.2.trans ht.2⟩]
      exact storeMenu_ports x _ _ b) hξx hξv i⟩

include htube in
theorem run_increment {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ runHorizon) (d : Billed) :
    |(G).driver t.toNNReal (billedRow d) - (G).driver a.toNNReal (billedRow d)| ≤ 1 / 1000 := by
  have h1 := htube t ⟨ha.trans hat, ht⟩ d
  have h2 := htube a ⟨ha, hat.trans ht⟩ d
  calc _ ≤ |(G).driver t.toNNReal (billedRow d)| + |(G).driver a.toNNReal (billedRow d)| := abs_sub _ _
    _ ≤ _ := by linarith

end
end MindFormal.A705SupportPrograms.Shared
