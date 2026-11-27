import MindFormal.Example.A617PaperConsumers.NORProgram
import MindFormal.Example.A617PaperConsumers.NORReadback

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem mode_complete {M n : ℕ} (P : PageBank.Program M n)
    (l : Fin (n + 1) → Fin 3 ⊕ Unit) (c : Fin n → Fin 3)
    (h0 : l 0 = Sum.inl 2) (hp : ∀ j : Fin n, l j.succ = Sum.inl (c j)) :
    PageBank.mode P l = some none := by
  have hroute (xs : List (Fin n)) (marks : Fin M → Bool) :
      PageBank.route P l marks xs = none := by
    induction xs generalizing marks with
    | nil => rfl
    | cons j js ih => simp only [PageBank.route, hp j]; exact ih _
  unfold PageBank.mode
  rw [h0, hroute]

theorem menu_readback_bounds {N n : ℕ} (hN : 5 ≤ N) (m : ReceivedMode n)
    (hm : m.1 = some none) :
    (∀ i, |menu hN m i - readbackDisplay hN (inputScale N n) m.2.1 i| ≤ 1) ∧
    ∀ i, menu hN m i ≤ N ^ 2 * (1000 * (1 + relationScale n)) := by
  have hU : 1 ≤ inputScale N n := by
    have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := relationScale_ge n
    dsimp [inputScale]; nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (sub_nonneg.mpr hr)]
  constructor
  · intro i
    have he := primary_extra hN m i
    dsimp only [menu]; rw [hm]
    convert (abs_of_nonneg he.1).trans_le he.2 using 1
    ring
  · intro i
    have hb : menu hN m i ≤ 10 * inputScale N n := by
      by_cases h0 : i = port hN 0
      · subst i
        have he := (primary_extra hN m (port hN 0)).2
        simpa only [menu, hm, readback_at_port, zero_add] using he.trans
          (show (1 : ℝ) ≤ 10 * inputScale N n by linarith)
      · by_cases h1 : i = port hN 1
        · subst i
          have he := (primary_extra hN m (port hN 1)).2
          simpa only [menu, hm, readback_at_port, zero_add] using he.trans
            (show (1 : ℝ) ≤ 10 * inputScale N n by linarith)
        · simpa only [menu, hm, ite_eq_right h0, ite_eq_right h1, add_zero] using
            (readback_le hN (show 0 ≤ inputScale N n by linarith) m.2.1 i).trans
              (show inputScale N n ≤ 10 * inputScale N n by linarith)
    convert hb using 1
    dsimp [inputScale]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {N M n : ℕ}
  (hN : 5 ≤ N) (s : ℝ) (hs : 0 < s) (P : PageBank.Program M n)
  (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B) (H : ℝ≥0) (ω : Ω)

local notation "bank" => experiment hN s hs P B hB H
local notation "run" => StateExperiment.supportHistory (experiment hN s hs P B hB H) ω

theorem input_readback (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (D : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) (c : Fin n → Fin N) (i₀ : Fin N)
    (hD : τ + (n : ℝ) * (1 / 5) + 1 / 5 ≤ D)
    (hheader : (((run).native D false).search 0).event = some (τ, label hN 2))
    (hp : ∀ j : Fin n, (((run).native D false).search (j.val + 1)).event =
      some (τ + (j.val + 1 : ℝ) * (1 / 5), c j))
    (hend : (((run).native D false).search n).event = some (τ + n * (1 / 5), i₀)) :
    (∀ r ∈ Ioc (τ + n * (1 / 5)) (τ + n * (1 / 5) + 1 / 5), ∀ i,
      (run).input r i ≤ N ^ 2 * (1000 * (1 + relationScale n))) ∧
    ∀ r ∈ Ioc (τ + n * (1 / 5)) (τ + n * (1 / 5) + 1 / 5), ∀ i,
      |(run).input r i - readbackDisplay hN (inputScale N n) (toGate i₀ == 2) i| ≤ 1 := by
  let hist := ((((run).toFinite D).coupledHistory false).val)
  have hslot k {t : ℝ} {i : Fin N}
      (he : (((run).native D false).search k).event = some (t, i)) :
      hist.val k = (t, Sum.inl i) := by
    have hh := (bank).support_record_eq D false k ω
    rw [he] at hh
    exact hh
  have hm r (hr : r ∈ Ioc (τ + n * (1 / 5)) (τ + n * (1 / 5) + 1 / 5)) :
      feedbackMode P (labels (actionPast r hist)) = (some none, toGate i₀ == 2) := by
    have hh : (labels (n := n) (actionPast r hist)) 0 = Sum.inl 2 := by
      have ht : τ < r := by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _, hr.1]
      simp [labels, actionPast, hslot 0 hheader, ht, toGate_label]
    have hg (j : Fin n) : (labels (actionPast r hist)) j.succ = Sum.inl (toGate (c j)) := by
      have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
      have ht : τ + (j.val + 1 : ℝ) * (1 / 5) < r := by linarith [hr.1]
      simp only [labels, Fin.val_succ, actionPast, hslot (j.val + 1) (hp j),
        ite_eq_left ht, Sum.map_inl]
    have hd := mode_complete P _ (toGate ∘ c) hh hg
    have ht : τ + (n : ℝ) * (1 / 5) < r := hr.1
    simp only [feedbackMode, hd]
    simp only [labels, actionPast, hslot n hend, ite_eq_left ht, Sum.map_inl]
  constructor <;> intro r hr i <;>
    rw [input_from_record hN s hs P B hB H ω hω D r
      ⟨by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _, hr.1], hr.2.trans hD⟩
      (by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _, hr.1])]
  · exact (menu_readback_bounds hN (receivedMode P (actionPast r hist))
      (congrArg Prod.fst (hm r hr))).2 i
  · have hb := (menu_readback_bounds hN (receivedMode P (actionPast r hist))
      (congrArg Prod.fst (hm r hr))).1 i
    have he : (receivedMode P (actionPast r hist)).2.1 = (toGate i₀ == 2) :=
      congrArg Prod.snd (hm r hr)
    rw [he] at hb
    exact hb

end
end MindFormal.A617PaperConsumers.Moving.NOR
