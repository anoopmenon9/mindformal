import MindFormal.Example.A617PaperConsumers.NORWorld
import MindFormal.Run.A617PaperConsumers.BoundedClocks

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem display_at_port {N : ℕ} (hN : 5 ≤ N) (U : ℝ) (a b : Bool) (c : Fin 2) :
    display hN U a b (port hN c) = 0 := by
  fin_cases c <;> norm_num [display, port, label, Fin.ext_iff]

theorem display_le {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (hU : 0 ≤ U) (a b : Bool) (i : Fin N) :
    display hN U a b i ≤ 10 * U := by
  by_cases h0 : i = label hN 0
  · subst i; cases a <;> cases b <;> norm_num [display, label] <;> linarith
  · by_cases h1 : i = label hN 1
    · subst i; cases a <;> cases b <;> norm_num [display, label] <;> linarith
    · by_cases h2 : i = label hN 2
      · subst i; cases a <;> cases b <;> norm_num [display, label] <;> linarith
      · simpa only [display, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, add_zero] using
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hU)

theorem primary_extra {N n : ℕ} (hN : 5 ≤ N) (m : ReceivedMode n) (i : Fin N) :
    (if i = port hN 0 then primaryLevel m else 0) +
      (if i = port hN 1 then 1 - primaryLevel m else 0) ∈ Icc (0 : ℝ) 1 := by
  have hm := primaryLevel_bounds m
  have hp : port hN 0 ≠ port hN 1 := by norm_num [port, Fin.ext_iff]
  by_cases h0 : i = port hN 0
  · subst i; simpa [hp] using hm
  · by_cases h1 : i = port hN 1
    · subst i; simp [Ne.symm hp]; constructor <;> linarith
    · simp [h0, h1]

theorem menu_gate_bounds {N n : ℕ} (hN : 5 ≤ N) (m : ReceivedMode n)
    (j : Fin n) (a b : Bool) (hm : m.1 = some (some (j, a, b))) :
    (∀ i, |menu hN m i - display hN (inputScale N j) a b i| ≤ 1) ∧
    ∀ i, menu hN m i ≤ N ^ 2 * (1000 * (1 + relationScale j)) := by
  have hU : 1 ≤ inputScale N j := by
    have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := relationScale_ge j
    have hn2 : (25 : ℝ) ≤ N ^ 2 := by nlinarith
    have hmul := mul_le_mul hn2 (show (6 : ℝ) ≤ 1 + relationScale j by linarith)
      (by norm_num) (by norm_num)
    dsimp [inputScale]; nlinarith
  constructor
  · intro i
    have he := primary_extra hN m i
    dsimp only [menu]; rw [hm]
    convert (abs_of_nonneg he.1).trans_le he.2 using 1
    ring
  · intro i
    have hc : menu hN m i ≤ 10 * inputScale N j := by
      by_cases h0 : i = port hN 0
      · subst i
        have he := (primary_extra hN m (port hN 0)).2
        simpa only [menu, hm, display_at_port, zero_add] using he.trans
          (show (1 : ℝ) ≤ 10 * inputScale N j by linarith)
      · by_cases h1 : i = port hN 1
        · subst i
          have he := (primary_extra hN m (port hN 1)).2
          simpa only [menu, hm, display_at_port, zero_add] using he.trans
            (show (1 : ℝ) ≤ 10 * inputScale N j by linarith)
        · simpa only [menu, hm, ite_eq_right h0, ite_eq_right h1, add_zero] using
            display_le hN (show 0 ≤ inputScale N j by linarith) a b i
    convert hc using 1
    dsimp [inputScale]
    ring

theorem menu_header_bounds {N n : ℕ} (hN : 5 ≤ N) (m : ReceivedMode n)
    (hm : m.1 = none) :
    (∀ i, |menu hN m i - display hN (600 * N ^ 2) false false i| ≤ 1) ∧
    ∀ i, menu hN m i ≤ 600 * N ^ 2 := by
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hU : (1 : ℝ) ≤ 600 * N ^ 2 := by nlinarith [sq_nonneg ((N : ℝ) - 5)]
  constructor
  · intro i
    have he := primary_extra hN m i
    dsimp only [menu]; rw [hm]
    convert (abs_of_nonneg he.1).trans_le he.2 using 1
    ring
  · intro i
    by_cases h0 : i = port hN 0
    · subst i
      have he := (primary_extra hN m (port hN 0)).2
      simpa only [menu, hm, display_at_port, zero_add] using he.trans hU
    · by_cases h1 : i = port hN 1
      · subst i
        have he := (primary_extra hN m (port hN 1)).2
        simpa only [menu, hm, display_at_port, zero_add] using he.trans hU
      · simp only [menu, hm, ite_eq_right h0, ite_eq_right h1, add_zero, display]
        split_ifs <;> first | contradiction | linarith

variable {Ω : Type*} [MeasurableSpace Ω] {N M n : ℕ}
  (hN : 5 ≤ N) (s : ℝ) (hs : 0 < s) (P : PageBank.Program M n)
  (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B) (H : ℝ≥0)
  (ω : Ω)

local notation "bank" => experiment hN s hs P B hB H
local notation "run" => StateExperiment.supportHistory (experiment hN s hs P B hB H) ω

theorem input_from_record (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (D : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (D : ℝ)) (hpos : 0 < t) :
    (run).input t = menu hN (receivedMode P (actionPast t
      ((((run).toFinite D).coupledHistory false).val))) := by
  rw [physicalGlobal_input_eq (run) D t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if (bank).own.data.toPhysicalNoiseData.Good ω then
    (bank).world.world t (actionPast t (((run).toFinite D).coupledHistory false).val) ω else 0) = _
  rw [ite_eq_left hω]
  change (fun m : Bool × ReceivedMode n ↦ if m.1 then menu hN m.2 else 0)
    ((Fintype.equivFin (Bool × ReceivedMode n)).symm
      ((Fintype.equivFin (Bool × ReceivedMode n)) (decide (0 < t), receivedMode P
        (actionPast t (((run).toFinite D).coupledHistory false).val)))) = _
  simp only [Equiv.symm_apply_apply, decide_eq_true hpos, ite_true]

theorem header_mode_before (hist : FiniteActionHistory (Fin N)) (t : ℝ)
    (ht : t ≤ (hist.val 0).1) :
    PageBank.mode P (labels (n := n) (actionPast t hist)) = none := by
  simp [PageBank.mode, labels, actionPast, not_lt_of_ge ht, emptyActionSlot]

theorem header_mode_absent (hist : FiniteActionHistory (Fin N)) (t : ℝ)
    (hh : (hist.val 0).2 = Sum.inr ()) :
    PageBank.mode P (labels (n := n) (actionPast t hist)) = none := by
  by_cases ht : (hist.val 0).1 < t
  · simp [PageBank.mode, labels, actionPast, ht, hh]
  · exact header_mode_before P hist t (le_of_not_gt ht)

theorem presented_header {t : ℝ} (ht : t ≤ (cappedFirstAct (run) : ℝ)) :
    PageBank.mode P (labels (actionPast t
      ((((run).toFinite (cappedFirstAct (run))).coupledHistory false).val))) = none := by
  let τ := cappedFirstAct (run)
  let S := (run).native τ false
  let hist := ((((run).toFinite τ).coupledHistory false).val)
  have hh := (bank).support_record_eq τ false 0 ω
  cases he : (S.search 0).event with
  | none =>
    apply header_mode_absent P
    rw [he] at hh
    change hist.val 0 = emptyActionSlot (Fin N) at hh
    rw [hh]; rfl
  | some p =>
    have ha := (S.search 0).attained p.1 p.2 he
    have hp0 : 0 ≤ p.1 := by simpa only [S.initial_release] using ha.1
    have hc := cappedFirstAct_hit (run) τ he (ha.2.1.trans (cappedFirstAct_le (run)))
    have hc' : (τ : ℝ) = p.1 := by
      simpa only [Real.coe_toNNReal _ hp0] using congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hc
    apply header_mode_before P
    rw [he] at hh
    change hist.val 0 = (p.1, Sum.inl p.2) at hh
    rw [hh]
    exact ht.trans hc'.le

theorem header_input (hω : (bank).own.data.toPhysicalNoiseData.Good ω) :
    (∀ r ∈ Ioc 0 (cappedFirstAct (run) : ℝ), ∀ i, (run).input r i ≤ 600 * N ^ 2) ∧
    ∀ r ∈ Ioc 0 (cappedFirstAct (run) : ℝ), ∀ i,
      |(run).input r i - display hN (600 * N ^ 2) false false i| ≤ 1 := by
  have hm r (hr : r ∈ Ioc 0 (cappedFirstAct (run) : ℝ)) := menu_header_bounds hN
    (receivedMode P (actionPast r
      ((((run).toFinite (cappedFirstAct (run))).coupledHistory false).val)))
    (presented_header hN s hs P B hB H ω hr.2)
  constructor <;> intro r hr i <;>
    rw [input_from_record hN s hs P B hB H ω hω _ r ⟨hr.1.le, hr.2⟩ hr.1]
  · exact (hm r hr).2 i
  · exact (hm r hr).1 i

end
end MindFormal.A617PaperConsumers.Moving.NOR
