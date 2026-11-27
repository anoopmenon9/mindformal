import MindFormal.Example.A617PaperConsumers.NORRouting

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N M n : ℕ}
  (hN : 5 ≤ N) (s : ℝ) (hs : 0 < s) (P : PageBank.Program M n)
  (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B) (H : ℝ≥0) (ω : Ω)

local notation "bank" => experiment hN s hs P B hB H
local notation "run" => StateExperiment.supportHistory (experiment hN s hs P B hB H) ω

/-- Native refractory separation determines the received prefix. The
router copies its actual labels, irrespective of whether they are correct. -/
theorem routing_on_gate (D : ℝ≥0) {τ : ℝ} (c : Fin n → Fin N) (j : Fin n)
    (hheader : (((run).native D false).search 0).event = some (τ, label hN 2))
    (hprev : ∀ k : Fin n, k.val < j.val →
      (((run).native D false).search (k.val + 1)).event =
        some (τ + (k.val + 1 : ℝ) * (1 / 5), c k)) :
    ∀ r ∈ Ioc (τ + (j.val : ℝ) * (1 / 5)) (τ + (j.val : ℝ) * (1 / 5) + 1 / 5),
      PageBank.mode P (labels (actionPast r ((((run).toFinite D).coupledHistory false).val))) =
        some (some (j, PageBank.copiedMarks P (toGate ∘ c) j (P.gates j).1,
          PageBank.copiedMarks P (toGate ∘ c) j (P.gates j).2.1)) := by
  let S := (run).native D false
  let hist := ((((run).toFinite D).coupledHistory false).val)
  have hslot k {t : ℝ} {i : Fin N} (he : (S.search k).event = some (t, i)) :
      hist.val k = (t, Sum.inl i) := by
    have hh := (bank).support_record_eq D false k ω
    rw [he] at hh
    exact hh
  have hcur : ∃ i, (S.search j.val).event = some (τ + (j.val : ℝ) * (1 / 5), i) := by
    by_cases hj : j.val = 0
    · refine ⟨label hN 2, ?_⟩
      rw [hj]
      simpa only [Nat.cast_zero, zero_mul, add_zero] using hheader
    · let k : Fin n := ⟨j.val - 1, by omega⟩
      have hk : k.val + 1 = j.val := by dsimp [k]; omega
      refine ⟨c k, ?_⟩
      have hh := hprev k (by dsimp [k]; omega)
      have hk' : (k.val : ℝ) + 1 = j.val := by exact_mod_cast hk
      rw [hk, hk'] at hh
      exact hh
  obtain ⟨i₀, hcur⟩ := hcur
  intro r hr
  apply PageBank.mode_at P (labels (actionPast r hist)) (toGate ∘ c) j 2
  · have ht : τ < r := by nlinarith [show (0 : ℝ) ≤ j.val from Nat.cast_nonneg _, hr.1]
    simp [labels, actionPast, hslot 0 hheader, ht, toGate_label]
  · intro k hk
    have hkt : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hk
    have ht : τ + (k.val + 1 : ℝ) * (1 / 5) < r := by linarith [hr.1]
    simp only [labels, Fin.val_succ, actionPast, hslot (k.val + 1) (hprev k hk),
      ite_eq_left ht, Sum.map_inl, Function.comp_apply]
  · cases he : (S.search (j.val + 1)).event with
    | none =>
      have hh := (bank).support_record_eq D false (j.val + 1) ω
      rw [he] at hh
      change hist.val (j.val + 1) = emptyActionSlot (Fin N) at hh
      simp [labels, actionPast, hh, emptyActionSlot]
    | some p =>
      have ht := ((S.search (j.val + 1)).attained p.1 p.2 he).1
      rw [S.next_release j.val _ i₀ hcur] at ht
      have hpause : (run).pause false = (1 / 5 : ℝ) := by
        change (mind hN s).pause false = (1 / 5 : ℝ)
        norm_num [mind, base, RationalMind.toInstance]
      rw [hpause] at ht
      have hnot : ¬p.1 < r := not_lt.mpr (hr.2.trans ht)
      simp [labels, actionPast, hslot (j.val + 1) he, hnot, emptyActionSlot]

theorem input_on_gate (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (D : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) (c : Fin n → Fin N) (j : Fin n)
    (hD : τ + (j.val + 1 : ℝ) * (1 / 5) ≤ D)
    (hheader : (((run).native D false).search 0).event = some (τ, label hN 2))
    (hprev : ∀ k : Fin n, k.val < j.val →
      (((run).native D false).search (k.val + 1)).event =
        some (τ + (k.val + 1 : ℝ) * (1 / 5), c k)) :
    (∀ r ∈ Ioc (τ + (j.val : ℝ) * (1 / 5)) (τ + (j.val : ℝ) * (1 / 5) + 1 / 5), ∀ i,
      (run).input r i ≤ N ^ 2 * (1000 * (1 + relationScale j))) ∧
    ∀ r ∈ Ioc (τ + (j.val : ℝ) * (1 / 5)) (τ + (j.val : ℝ) * (1 / 5) + 1 / 5), ∀ i,
      |(run).input r i - display hN (inputScale N j)
        (PageBank.copiedMarks P (toGate ∘ c) j (P.gates j).1)
        (PageBank.copiedMarks P (toGate ∘ c) j (P.gates j).2.1) i| ≤ 1 := by
  have hm r (hr : r ∈ Ioc (τ + (j.val : ℝ) * (1 / 5)) (τ + (j.val : ℝ) * (1 / 5) + 1 / 5)) :=
    menu_gate_bounds hN
      (receivedMode P (actionPast r ((((run).toFinite D).coupledHistory false).val)))
      j _ _ (routing_on_gate hN s hs P B hB H ω D c j hheader hprev r hr)
  constructor <;> intro r hr i <;>
    rw [input_from_record hN s hs P B hB H ω hω D r
      ⟨by nlinarith [show (0 : ℝ) ≤ j.val from Nat.cast_nonneg _, hr.1], by linarith [hr.2]⟩
      (by nlinarith [show (0 : ℝ) ≤ j.val from Nat.cast_nonneg _, hr.1])]
  · exact (hm r hr).2 i
  · exact (hm r hr).1 i

end
end MindFormal.A617PaperConsumers.Moving.NOR
