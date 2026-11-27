import MindFormal.Chapters.Ch13.A737AllaisWitness.Track
import MindFormal.Run.A630TwoRaces.FirstTime
import MindFormal.Run.GroupsWorld.NativeMargins

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The two native first acts on the certified run: the action race reads the
outputs' activities against `1/20`; the first act is A_o in the first
response window and, after the refractory five units, the next act is D_o in
the second response window. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A617Choice A630TwoRaces
  CountableContinuationRepair A730ValueChoice
open scoped NNReal ENNReal

variable {c : Cal} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : PageFamily.Coord 16 → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}

theorem exp_neg_four : Real.exp (-4) ≤ 3 / 80 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 4) (by norm_num)]
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h2 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2 ⊢
  linarith

/-- The reference outputs' race facts for both problems. -/
theorem reference_race (F : Facts c) :
    (∀ t ∈ Ico 0 (2 * dd + Real.log F.K), ∀ j : Fin 16, 12 ≤ j.val → xbar c j t ≤ 1 / 40) ∧
    (1 / 5 - c.g) * (5 / 8) ≤ xbar c 12 (2 * dd + 1) ∧
    (∀ t ∈ Icc (2 * dd + Real.log F.K) (2 * dd + 1),
      F.dJ * (1 - 1 / F.K) / 15 ≤ xbar c 12 t - xbar c 13 t ∧
      xbar c 14 t ≤ 0 ∧ xbar c 15 t ≤ 0) ∧
    (∀ t ∈ Ico (2 * dd + 5) (4 * dd + 11 + Real.log F.K), ∀ j : Fin 16, 12 ≤ j.val →
      xbar c j t ≤ 1 / 40) ∧
    (1 / 5 - c.g) * (5 / 8) ≤ xbar c 15 (4 * dd + 12) ∧
    (∀ t ∈ Icc (4 * dd + 11 + Real.log F.K) (4 * dd + 12),
      F.dJ * (1 - 1 / F.K) / 15 ≤ xbar c 15 t - xbar c 14 t ∧
      xbar c 12 t ≤ 1 / 40 ∧ xbar c 13 t ≤ 1 / 40) := by
  have hd := dd_pos
  have hd1 := dd_small
  obtain ⟨hA0, hB0, hC0, hD0⟩ := J_nonneg F
  obtain ⟨hA1, hB1, hC1, hD1⟩ := J_le F
  obtain ⟨o1, o2, o3, o4, o5⟩ := output_paths F
  have hg0 : 0 ≤ c.g := by linarith [F.g_low]
  have hlo : 0 < 1 / 5 - c.g := by linarith [F.g_high]
  have m1 := response_margins (g := c.g) (K := F.K) (ΔJ := F.dJ) (Jw := c.JA) (Jr := c.JB)
    hg0 hlo F.K_gt F.pre hA1 hB0 hB1 F.leadAB F.dJ_pos.le
  have m2 := response_margins (g := c.g) (K := F.K) (ΔJ := F.dJ) (Jw := c.JD) (Jr := c.JC)
    hg0 hlo F.K_gt F.pre hD1 hC0 hC1 F.leadDC F.dJ_pos.le
  have hK := m1.2.2.1
  have hK1 := F.K_log
  have e4 := exp_neg_four
  have hgh : 2 / 3 - c.g ≤ 2 / 3 := by linarith
  -- the first problem's outputs after their response
  have late12 : ∀ t, 2 * dd + 5 ≤ t → xbar c 12 t ≤ 1 / 40 ∧ xbar c 13 t ≤ 1 / 40 := by
    intro t ht
    have h := o3 t (by linarith)
    have he : Real.exp (-(t - (2 * dd + 1))) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
    have hp : 0 ≤ 2 / 3 - c.g := by linarith [F.g_high]
    constructor <;> nlinarith [Real.exp_pos (-(t - (2 * dd + 1)))]
  have hOC : ∀ t, 0 ≤ t → t < 4 * dd + 11 + Real.log F.K →
      xbar c 14 t ≤ 1 / 40 ∧ xbar c 15 t ≤ 1 / 40 := by
    intro t ht0 ht
    rcases le_or_gt t (4 * dd + 11) with h | h
    · rw [(o4 t ⟨ht0, h⟩).1, (o4 t ⟨ht0, h⟩).2]; norm_num
    · rw [(o5 t h.le).1, (o5 t h.le).2, add_comm c.JC c.JD]
      exact ⟨(m2.1 (t - (4 * dd + 11)) ⟨by linarith, by linarith⟩).2,
        (m2.1 (t - (4 * dd + 11)) ⟨by linarith, by linarith⟩).1⟩
  refine ⟨fun t ht j hj ↦ ?_, ?_, fun t ht ↦ ?_, fun t ht j hj ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · have hc : j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by
      have : j.val < 16 := j.isLt
      interval_cases h : j.val <;> simp [Fin.ext_iff, h]
    rcases le_or_gt t (2 * dd) with h | h
    · rcases hc with rfl | rfl | rfl | rfl
      · rw [(o1 t ⟨ht.1, h⟩).1]; norm_num
      · rw [(o1 t ⟨ht.1, h⟩).2]; norm_num
      · exact (hOC t ht.1 (by linarith [ht.2])).1
      · exact (hOC t ht.1 (by linarith [ht.2])).2
    · have hτ : t - 2 * dd ∈ Icc 0 (Real.log F.K) := ⟨by linarith, by linarith [ht.2]⟩
      rcases hc with rfl | rfl | rfl | rfl
      · rw [(o2 t ⟨h.le, by linarith [ht.2]⟩).1]; exact (m1.1 _ hτ).1
      · rw [(o2 t ⟨h.le, by linarith [ht.2]⟩).2, add_comm c.JB c.JA]; exact (m1.1 _ hτ).2
      · exact (hOC t ht.1 (by linarith [ht.2])).1
      · exact (hOC t ht.1 (by linarith [ht.2])).2
  · rw [(o2 _ ⟨by linarith, le_rfl⟩).1, show 2 * dd + 1 - 2 * dd = 1 by ring]
    exact m1.2.1
  · have hτ : t - 2 * dd ∈ Icc (Real.log F.K) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [(o2 t ⟨by linarith [ht.1], ht.2⟩).1, (o2 t ⟨by linarith [ht.1], ht.2⟩).2,
        add_comm c.JB c.JA]
      exact m1.2.2.2.1 _ hτ
    · rw [(o4 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1]
    · rw [(o4 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2]
  · have hc : j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by
      have : j.val < 16 := j.isLt
      interval_cases h : j.val <;> simp [Fin.ext_iff, h]
    rcases hc with rfl | rfl | rfl | rfl
    · exact (late12 t ht.1).1
    · exact (late12 t ht.1).2
    · exact (hOC t (by linarith [ht.1]) ht.2).1
    · exact (hOC t (by linarith [ht.1]) ht.2).2
  · rw [(o5 _ (by linarith)).2, show 4 * dd + 12 - (4 * dd + 11) = 1 by ring]
    exact m2.2.1
  · have hτ : t - (4 * dd + 11) ∈ Icc (Real.log F.K) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨?_, (late12 t (by linarith [ht.1])).1, (late12 t (by linarith [ht.1])).2⟩
    rw [(o5 t (by linarith [ht.1])).1, (o5 t (by linarith [ht.1])).2, add_comm c.JC c.JD]
    exact m2.2.2.2.1 _ hτ

variable (F : Facts c) {ε ς b : ℝ} (hs : 0 < ς) (S : Small c ε b) {ω : Ω}
  (G : Run hB hnull F hs S ω)

include G in
theorem run_physical (s : ℝ) :
    PhysicalMindState ((experiment hB hnull F S.ε_pos hs).observed.path () s.toNNReal ω) := by
  have h := G.realization.path.physical s
  rwa [G.realization.state] at h

include G in
/-- The action guard: an output's activity less `1/20`; every other content `−1`. -/
theorem run_guard {s : ℝ} (hs' : s ∈ Icc 0 (Hall : ℝ)) (i : Fin 16) :
    (12 ≤ i.val → (experiment hB hnull F S.ε_pos hs).observed.nativeGuard Hall ω () false s i =
      mindActivity (G.realization.path.state s) i - 1 / 20) ∧
    (i.val < 12 → (experiment hB hnull F S.ε_pos hs).observed.nativeGuard Hall ω () false s i =
      -1) := by
  have hp := run_physical F hs S G s
  rw [guardProcess_native (experiment hB hnull F S.ε_pos hs).observed () false Hall ω hs' i]
  have hstate : physicalRetract
      ((experiment hB hnull F S.ε_pos hs).observed.path () s.toNNReal ω) = ⟨_, hp⟩ :=
    Subtype.ext (physicalRetract_of_physical hp)
  simp only [guardProcess, hstate, PhysicalNativeReads.guards, ContinuousMap.coe_mk,
    Bool.false_eq_true, ite_false]
  rw [G.realization.state]
  constructor <;> intro hi
  · have ho : ((experiment hB hnull F S.ε_pos hs).observed.member ()).reads.outputs i = true := by
      change decide (12 ≤ i.val) = true; simpa using hi
    simp only [ho, ite_true]; rfl
  · have ho : ((experiment hB hnull F S.ε_pos hs).observed.member ()).reads.outputs i = false := by
      change decide (12 ≤ i.val) = false; simpa using hi
    simp only [ho, Bool.false_eq_true, ite_false]

include G in
/-- The action score: every content's activity. -/
theorem run_score {s : ℝ} (hs' : s ∈ Icc 0 (Hall : ℝ)) (i : Fin 16) :
    (experiment hB hnull F S.ε_pos hs).observed.nativeScore Hall ω () false s i =
      mindActivity (G.realization.path.state s) i := by
  have hp := run_physical F hs S G s
  unfold ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hs']
  change ((experiment hB hnull F S.ε_pos hs).observed.member ()).reads.scores false
    (physicalRetract ((experiment hB hnull F S.ε_pos hs).observed.path () s.toNNReal ω)) i = _
  have hstate : physicalRetract
      ((experiment hB hnull F S.ε_pos hs).observed.path () s.toNNReal ω) = ⟨_, hp⟩ :=
    Subtype.ext (physicalRetract_of_physical hp)
  rw [hstate, G.realization.state]
  rfl

include G in
/-- Both native first acts on the certified run, at tracking error at most `10⁻⁶`:
record 0 is A_o's output in the first response window, record 1 is D_o's output in
the second response window. -/
theorem run_choices (hE : Etrack c ε b ≤ 1 / 10 ^ 6) :
    (∃ t ∈ Icc (2 * dd + Real.log F.K) (2 * dd + 1),
      ((experiment hB hnull F S.ε_pos hs).observed.records Hall ω () false).val.val 0 =
        (t, Sum.inl 12)) ∧
    (∃ t ∈ Icc (4 * dd + 11 + Real.log F.K) (4 * dd + 12),
      ((experiment hB hnull F S.ε_pos hs).observed.records Hall ω () false).val.val 1 =
        (t, Sum.inl 15)) := by
  have hd := dd_pos
  have hd1 := dd_small
  have hK := Real.log_pos F.K_gt
  have hK1 := F.K_log
  have hdl := F.deadline
  have hld := F.lead
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := reference_race F
  set E := (experiment hB hnull F S.ε_pos hs).observed
  have hH : (Hall : ℝ) = 4 * dd + 12 := Hall_coe
  have hx (t : ℝ) (ht : t ∈ Icc 0 (Hall : ℝ)) (i : Fin 16) :
      |mindActivity (G.realization.path.state t) i - xbar c i t| ≤ 1 / 10 ^ 6 :=
    (run_track F hs S G (by rwa [hH] at ht) i).trans hE
  have hout (i : Fin 16) (hi : ¬ 12 ≤ i.val) : i.val < 12 := by omega
  -- record 0
  have slot0 : ∃ t ∈ Icc (2 * dd + Real.log F.K) (2 * dd + 1),
      (E.records Hall ω () false).val.val 0 = (t, Sum.inl 12) := by
    apply ObservedContinuation.RaceMargin.native_mark
    have hrel : E.nativeRelease Hall ω () false 0 = 0 := by
      unfold ObservedContinuation.nativeRelease
      rw [(E.nativeSchedule Hall ω () false).initial_release,
        experiment_release hB hnull F S.ε_pos hs ω false]
      simp
    refine ⟨by rw [hrel]; linarith, by rw [hH]; linarith, ?_, ?_, ?_⟩
    · intro t ht0 ht j
      rw [hrel] at ht0
      have htH : t ∈ Icc 0 (Hall : ℝ) := ⟨ht0, by rw [hH]; linarith⟩
      by_cases hj : 12 ≤ j.val
      · rw [(run_guard F hs S G htH j).1 hj]
        have := (abs_le.mp (hx t htH j)).2
        have := r1 t ⟨ht0, ht⟩ j hj
        linarith
      · rw [(run_guard F hs S G htH j).2 (hout j hj)]; norm_num
    · have htH : 2 * dd + 1 ∈ Icc 0 (Hall : ℝ) := ⟨by linarith, by rw [hH]; linarith⟩
      rw [(run_guard F hs S G htH 12).1 (by decide)]
      have := (abs_le.mp (hx _ htH 12)).1
      linarith
    · intro t ht j hj hgj
      have htH : t ∈ Icc 0 (Hall : ℝ) := ⟨by linarith [ht.1], by rw [hH]; linarith [ht.2]⟩
      obtain ⟨d12, d14, d15⟩ := r3 t ht
      have a12 := abs_le.mp (hx t htH 12)
      have a13 := abs_le.mp (hx t htH 13)
      by_cases hj12 : 12 ≤ j.val
      · rw [(run_guard F hs S G htH j).1 hj12] at hgj
        have hc : j = 13 ∨ j = 14 ∨ j = 15 := by
          have : j.val < 16 := j.isLt
          have : j ≠ 12 := hj
          interval_cases h : j.val <;> simp_all [Fin.ext_iff]
        rcases hc with rfl | rfl | rfl
        · rw [(run_guard F hs S G htH 12).1 (by decide), run_score F hs S G htH,
            run_score F hs S G htH]
          constructor <;> linarith
        · have := (abs_le.mp (hx t htH 14)).2; linarith
        · have := (abs_le.mp (hx t htH 15)).2; linarith
      · rw [(run_guard F hs S G htH j).2 (hout j hj12)] at hgj; norm_num at hgj
  obtain ⟨t0, ht0, hrec0⟩ := slot0
  refine ⟨⟨t0, ht0, hrec0⟩, ?_⟩
  -- record 1: released five units after record 0
  have hsched : ((E.nativeSchedule Hall ω () false).search 0).event = some (t0, 12) := by
    have h := E.native_record_slot Hall ω () false 0
    rw [hrec0] at h
    have he : (E.nativeSearch Hall ω () false 0).event =
        ((E.nativeSchedule Hall ω () false).search 0).event := rfl
    rw [he] at h
    cases hev : ((E.nativeSchedule Hall ω () false).search 0).event with
    | none => rw [hev] at h; simp [emptyActionSlot] at h
    | some p =>
      rw [hev] at h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      rw [show p = (t0, 12) from Prod.ext h.1.symm h.2.symm]
  have hrel1 : E.nativeRelease Hall ω () false 1 = t0 + 5 := by
    unfold ObservedContinuation.nativeRelease
    rw [(E.nativeSchedule Hall ω () false).next_release 0 t0 12 hsched,
      experiment_release hB hnull F S.ε_pos hs ω false]
    have : (E.member ()).pause false = 5 := rfl
    rw [this]
    simp only [NNReal.coe_zero]
    exact max_eq_left (by linarith [ht0.1])
  apply ObservedContinuation.RaceMargin.native_mark
  refine ⟨by rw [hrel1]; linarith [ht0.2], by rw [hH], ?_, ?_, ?_⟩
  · intro t ht1 ht j
    rw [hrel1] at ht1
    have htH : t ∈ Icc 0 (Hall : ℝ) := ⟨by linarith [ht0.1], by rw [hH]; linarith⟩
    by_cases hj : 12 ≤ j.val
    · rw [(run_guard F hs S G htH j).1 hj]
      have := (abs_le.mp (hx t htH j)).2
      have := r4 t ⟨by linarith [ht0.1], ht⟩ j hj
      linarith
    · rw [(run_guard F hs S G htH j).2 (hout j hj)]; norm_num
  · have htH : 4 * dd + 12 ∈ Icc 0 (Hall : ℝ) := ⟨by linarith, by rw [hH]⟩
    rw [(run_guard F hs S G htH 15).1 (by decide)]
    have := (abs_le.mp (hx _ htH 15)).1
    linarith
  · intro t ht j hj hgj
    have htH : t ∈ Icc 0 (Hall : ℝ) := ⟨by linarith [ht.1], by rw [hH]; linarith [ht.2]⟩
    obtain ⟨d15, d12, d13⟩ := r6 t ht
    have a15 := abs_le.mp (hx t htH 15)
    have a14 := abs_le.mp (hx t htH 14)
    by_cases hj12 : 12 ≤ j.val
    · rw [(run_guard F hs S G htH j).1 hj12] at hgj
      have hc : j = 12 ∨ j = 13 ∨ j = 14 := by
        have : j.val < 16 := j.isLt
        have : j ≠ 15 := hj
        interval_cases h : j.val <;> simp_all [Fin.ext_iff]
      rcases hc with rfl | rfl | rfl
      · have := (abs_le.mp (hx t htH 12)).2; linarith
      · have := (abs_le.mp (hx t htH 13)).2; linarith
      · rw [(run_guard F hs S G htH 15).1 (by decide), run_score F hs S G htH,
          run_score F hs S G htH]
        constructor <;> linarith
    · rw [(run_guard F hs S G htH j).2 (hout j hj12)] at hgj; norm_num at hgj

end
end MindFormal.A737AllaisWitness
