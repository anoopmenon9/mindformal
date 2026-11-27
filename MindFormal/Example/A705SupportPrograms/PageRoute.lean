import MindFormal.Example.A705SupportPrograms.PageWorld
import MindFormal.Example.A705SupportPrograms.PageBlank
import MindFormal.Run.SupportRecords

set_option linter.style.header false
set_option linter.style.longLine false

/-! The lesson world's router read on the actual native record: before any act enters the probe
window it presents the lesson's phase display with the `.001` return; after the probe act it
presents the chosen record's next requested gate from the bits actually returned. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem probeSlot_none {K : ℕ} (w : Fin K → Bool) (l : Fin K → Fin 3 ⊕ Unit)
    (h : ∀ j, w j = true → (l j).isLeft = false) : probeSlot w l = none := by
  unfold probeSlot
  rw [dite_eq_right]
  rintro ⟨j, hw, hl⟩
  rw [h j hw] at hl; cases hl

theorem probeSlot_some {K : ℕ} (w : Fin K → Bool) (l : Fin K → Fin 3 ⊕ Unit) (p : Fin K)
    (hp : IsProbe w l p) (hb : ∀ j < p, ¬ IsProbe w l j) : probeSlot w l = some p := by
  unfold probeSlot
  rw [dite_eq_left ⟨p, hp⟩]
  congr 1
  exact (Fin.find_eq_iff _).mpr ⟨hp, hb⟩

theorem gateCount_eq {K : ℕ} (l : Fin K → Fin 3 ⊕ Unit) (p : Fin K) (m : ℕ) (hK : p.val + m < K)
    (hin : ∀ j : Fin K, p < j → j.val ≤ p.val + m → (l j).isLeft = true)
    (hout : ∀ j : Fin K, p.val + m < j.val → (l j).isLeft = false) : gateCount l p = m := by
  unfold gateCount
  have : (Finset.univ.filter fun j : Fin K ↦ p < j ∧ (l j).isLeft = true) =
      Finset.Ioc p ⟨p.val + m, hK⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioc]
    constructor
    · rintro ⟨hpj, hl⟩
      refine ⟨hpj, ?_⟩
      by_contra hn
      have : p.val + m < j.val := by
        have := not_le.mp hn
        exact this
      rw [hout j this] at hl; cases hl
    · rintro ⟨hpj, hjm⟩
      exact ⟨hpj, hin j hpj hjm⟩
  rw [this, Fin.card_Ioc]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] (L : Lesson) (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω)

local notation "run" => StateExperiment.supportHistory (experiment L ς hς G hG H) ω

/-- The native record's slot `j`, as the world reads it. -/
theorem slot_of_event (B : ℝ≥0) (j : ℕ) :
    (((run).toFinite B).coupledHistory false).val.val j =
      match (((run).native B false).search j).event with
      | none => emptyActionSlot (Fin 3)
      | some p => (p.1, Sum.inl p.2) := by
  have hh := (experiment L ς hς G hG H).support_record_eq B false j ω
  change (((run).toFinite B).coupledHistory false).val.val j = _ at hh
  rw [hh]
  cases (((run).native B false).search j).event <;> rfl

/-- Before any act enters the probe window, the world presents the lesson's phase display and
the most recent act's return. -/
theorem input_teach (hω : (experiment L ς hς G hG H).own.data.toPhysicalNoiseData.Good ω)
    (B : ℝ≥0) {t : ℝ} (ht : t ∈ Ioc 0 tDead) (htB : t ≤ B)
    (hnone : ∀ m τ i, (((run).native B false).search m).event = some (τ, i) → τ < t → τ < tProbe) :
    ∃ c, (run).input t = Page.menu L.taught (.inl (phase t, c) : Mode L.cap) := by
  have he := input_from_record L ς hς G hG H ω hω B t ⟨ht.1.le, htB⟩
  rw [he]
  set h := ((((run).toFinite B).coupledHistory false).val)
  have hph : phase t ≠ 4 := by
    unfold phase
    have := ht.2
    split_ifs <;> simp_all
  refine ⟨lastAct (reading L.slots t (actionPast t h)).2.2, ?_⟩
  unfold mode reading
  dsimp only
  rw [probeSlot_none]
  · simp only [hph, ite_false]
  · intro j hw
    simp only [actionPast]
    split_ifs with hlt
    · rw [slot_of_event L ς hς G hG H ω B j.val] at hlt ⊢
      cases hev : (((run).native B false).search j.val).event with
      | none => simp [hev, emptyActionSlot] at hlt ⊢
      | some p =>
        rw [hev] at hlt
        simp only at hlt
        have hp := hnone j.val p.1 p.2 hev hlt
        have hhj : (h.val j.val) = (p.1, Sum.inl p.2) := by
          change (((run).toFinite B).coupledHistory false).val.val j.val = _
          rw [slot_of_event L ς hς G hG H ω B j.val, hev]
        exfalso
        simp only [actionPast, hhj, hlt, ite_true, inWindow, decide_eq_true_eq] at hw
        linarith [hw.1]
    · rfl

theorem returnInput_bounds (c : Option (Fin 3)) (i : Fin 3) :
    0 ≤ returnInput c i ∧ returnInput c i ≤ 1 / 1000 := by
  rcases c with _ | c
  · simp [returnInput]
  · simp only [returnInput]; split_ifs <;> norm_num

theorem menu_teach (k : Fin 3) {G' : ℕ} (p : Fin 5) (hp : p ≠ 4) (c : Option (Fin 3)) (i : Fin 3) :
    Page.menu k (.inl (p, c) : Mode G') i = baseInput k p i + returnInput c i := by
  simp [Page.menu, hp]

theorem phase_display {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : phase t = 0 := by
  unfold phase; simp [ht.2]

theorem phase_pulse {t : ℝ} (ht : t ∈ Ioc (1 : ℝ) (1 + dTeach)) : phase t = 1 := by
  unfold phase; simp [not_le.mpr ht.1, ht.2]

theorem phase_blank {t : ℝ} (ht : t ∈ Ioc tBlank tProbe) : phase t = 2 := by
  have h1 : ¬ t ≤ 1 := by unfold tBlank at ht; linarith [ht.1, dTeach_pos]
  have h2 : ¬ t ≤ 1 + dTeach := by unfold tBlank at ht; linarith [ht.1]
  unfold phase; simp [h1, h2, ht.2]

theorem phase_probe {t : ℝ} (ht : t ∈ Ioc tProbe tDead) : phase t = 3 := by
  have h1 : ¬ t ≤ 1 := by unfold tProbe at ht; linarith [ht.1, dTeach_pos]
  have h2 : ¬ t ≤ 1 + dTeach := by unfold tProbe at ht; linarith [ht.1]
  have h3 : ¬ t ≤ tProbe := not_le.mpr ht.1
  unfold phase; simp [h1, h2, h3, ht.2]

/-- The lesson's display, pulse and late inputs on the actual run, from the router, for any
taught address. -/
theorem lesson_inputs (hω : (experiment L ς hς G hG H).own.data.toPhysicalNoiseData.Good ω)
    (B : ℝ≥0) (hB : tDead ≤ B) :
    DisplayInput (run) ∧ PulseInput L.taught (run) ∧
      ∀ T, tBlank ≤ T → T ≤ tDead →
        (∀ m τ i, (((run).native B false).search m).event = some (τ, i) → τ < T → τ < tProbe) →
        LateInput T (run) := by
  have hpd : tProbe ≤ tDead := by unfold tDead; linarith
  have hearly : ∀ t ≤ tProbe, ∀ m τ i, (((run).native B false).search m).event = some (τ, i) →
      τ < t → τ < tProbe := fun t ht _ _ _ _ hτ ↦ hτ.trans_le ht
  have hteach (t : ℝ) (ht : t ∈ Ioc 0 tDead)
      (hn : ∀ m τ i, (((run).native B false).search m).event = some (τ, i) → τ < t → τ < tProbe) :=
    input_teach L ς hς G hG H ω hω B ht (ht.2.trans hB) hn
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun T hT hTd hn r hr ↦ ?_⟩
  · have hrp : r ≤ tProbe := by unfold tProbe; linarith [hr.2, dTeach_pos]
    obtain ⟨c, hc⟩ := hteach r ⟨hr.1, hr.2.trans (by unfold tDead tProbe; linarith [dTeach_pos])⟩
      (hearly r hrp)
    rw [hc, phase_display hr]
    have r0 := returnInput_bounds c 0
    refine ⟨?_, ?_, fun i hi ↦ ?_⟩
    · rw [menu_teach _ 0 (by decide) c 0]; simp [baseInput]; linarith [r0.1]
    · rw [menu_teach _ 0 (by decide) c 0]; simp [baseInput]; linarith [r0.2]
    · rw [menu_teach _ 0 (by decide) c i]
      fin_cases i
      · exact absurd rfl hi
      · simp [baseInput]; linarith [(returnInput_bounds c 1).2]
      · simp [baseInput]; linarith [(returnInput_bounds c 2).2]
  · have hrp : r ≤ tProbe := by unfold tProbe; linarith [hr.2]
    obtain ⟨c, hc⟩ := hteach r ⟨by linarith [hr.1], hr.2.trans (by unfold tDead tProbe; linarith)⟩
      (hearly r hrp)
    rw [hc, phase_pulse hr]
    have rk := returnInput_bounds c L.taught
    refine ⟨?_, ?_, fun i hi ↦ ?_⟩
    · rw [menu_teach _ 1 (by decide) c L.taught]; simp [baseInput]; linarith [rk.1]
    · rw [menu_teach _ 1 (by decide) c L.taught]; simp [baseInput]; linarith [rk.2]
    · rw [menu_teach _ 1 (by decide) c i]
      have ri := returnInput_bounds c i
      simp [baseInput, hi]; linarith [ri.2]
  · obtain ⟨c, hc⟩ := hteach r ⟨by linarith [hr.1, tBlank_mem.1], hr.2.trans hTd⟩
      (fun m τ i he hτ ↦ by
        by_cases hτT : τ < T
        · exact hn m τ i he hτT
        · exfalso; linarith [hr.2])
    have hri (i : Fin 3) := returnInput_bounds c i
    by_cases hrp : r ≤ tProbe
    · rw [hc, phase_blank ⟨hr.1, hrp⟩]
      refine ⟨fun i _ ↦ ?_, ?_, fun _ ↦ ?_, fun h' ↦ absurd h' (not_lt.mpr hrp)⟩
      · rw [menu_teach _ 2 (by decide) c i]; simp [baseInput]; linarith [(hri i).2]
      · rw [menu_teach _ 2 (by decide) c 0]; simp [baseInput]; linarith [(hri 0).2]
      · rw [menu_teach _ 2 (by decide) c 0]; simp [baseInput]; linarith [(hri 0).2]
    · rw [hc, phase_probe ⟨not_le.mp hrp, hr.2.trans hTd⟩]
      refine ⟨fun i hi ↦ ?_, ?_, fun h' ↦ absurd h' hrp, fun _ ↦ ?_⟩
      · rw [menu_teach _ 3 (by decide) c i]
        fin_cases i
        · exact absurd rfl hi
        · simp [baseInput]; linarith [(hri 1).2]
        · simp [baseInput]; linarith [(hri 2).2]
      · rw [menu_teach _ 3 (by decide) c 0]; simp [baseInput]; linarith [(hri 0).2]
      · rw [menu_teach _ 3 (by decide) c 0]; simp [baseInput]; linarith [(hri 0).1]

end
end MindFormal.A705SupportPrograms.Page
