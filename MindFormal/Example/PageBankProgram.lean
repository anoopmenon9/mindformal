import MindFormal.Example.PageBankBlock
import MindFormal.Example.PageBankEntry
set_option linter.style.header false

/-! The finite program induction on the bank's own native records. -/
namespace MindFormal.PageBank
noncomputable section
open Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
  (H : ℝ≥0) (ω : Ω)

local notation "bank" => experiment P s hs G hG H
local notation "run" => StateExperiment.supportHistory (experiment P s hs G hG H) ω

/-- Correct native gate bits and a native focus event on every gate block. -/
def programCorrect (B : ℝ≥0) : Prop :=
  ∀ j : Fin n,
    (∃ i, (((run).native B false).search (j.val + 1)).event =
      some ((blockClock P s hs G hG H (j.val + 1) ω : ℝ), i) ∧
      (i == 2) = !(idealMarks P j (P.gates j).1 || idealMarks P j (P.gates j).2.1)) ∧
    ∃ k t i, t ∈ Icc ((blockClock P s hs G hG H j ω : ℝ) + 1 / 10)
      (blockClock P s hs G hG H (j.val + 1) ω : ℝ) ∧
      (((run).native B true).search k).event = some (t, i)

/-- The full finite-program certificate is derived on the original bank.
Only its stopped entering event and twelve coordinate innovation bounds are
used here; their probabilities and adaptation are discharged separately. -/
theorem program_path (B : ℝ≥0) (hB : (1 / 100 : ℝ) + n * (1 / 5) ≤ B)
    (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (hready : ω ∈ headerReady P s hs G hG H)
    (hξx : ∀ k < n, ∀ r ∈ Icc (blockClock P s hs G hG H k ω : ℝ)
      (blockClock P s hs G hG H (k + 1) ω : ℝ), ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i)) -
        (run).driver (blockClock P s hs G hG H k ω) (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ k < n, ∀ r ∈ Icc (blockClock P s hs G hG H k ω : ℝ)
      (blockClock P s hs G hG H (k + 1) ω : ℝ), ∀ i j,
      |(run).driver r.toNNReal (.inl (i, j)) -
        (run).driver (blockClock P s hs G hG H k ω) (.inl (i, j))| ≤ 1 / 1000) :
    programCorrect P s hs G hG H ω B := by
  let τ := headerClock P s hs G hG H ω
  let a (k : ℕ) : ℝ := blockClock P s hs G hG H k ω
  let S := (run).native B false
  let c (j : Fin n) : Fin 3 := ((S.search (j.val + 1)).event).elim 0 Prod.snd
  have ha k : 0 ≤ a k := (blockClock P s hs G hG H k ω).coe_nonneg
  have ha0 : a 0 = τ := by simp [a, blockClock, InWorld.blockClock, headerClock, τ]
  have has k : a (k + 1) = a k + 1 / 5 := by
    simp only [a, blockClock_succ, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
  have hab {k : ℕ} (hk : k ≤ n) : a k ≤ B := by
    have hh : a k ≤ 1 / 100 + k * (1 / 5) := blockClock_bound P s hs G hG H k ω
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have hhead : (S.search 0).event = some ((τ : ℝ), 2) ∧
      (∀ i, mindActivity ((run).state τ) i ≤ 91 / 100) ∧
      (∀ i, mindTrace ((run).state τ) i () ≤ 1) ∧
      (∀ i j, |mindRelation ((run).state τ) i j| ≤ 5) := headerReady_native P s hs G hG H ω hready B
    (show τ ≤ B from by
      have hh := hab (k := 0) (Nat.zero_le n)
      rw [ha0] at hh
      exact_mod_cast hh)
  have hehead : (S.search 0).event = some (a 0, 2) := by rw [ha0]; exact hhead.1
  have induction_step : ∀ k, k ≤ n →
      (∃ i, (S.search k).event = some (a k, i)) ∧
      (∀ i, mindActivity ((run).state (a k)) i ≤ 91 / 100) ∧
      (∀ i, mindTrace ((run).state (a k)) i () ≤ 1) ∧
      (∀ i j, |mindRelation ((run).state (a k)) i j| ≤ relationScale k) ∧
      (∀ j : Fin n, j.val < k → (S.search (j.val + 1)).event = some (a (j.val + 1), c j) ∧
        correct (copiedMarks P c j (P.gates j).1) (copiedMarks P c j (P.gates j).2.1) (c j)) ∧
      ∀ j : Fin n, j.val < k → ∃ l t i, t ∈ Icc (a j + 1 / 10) (a (j.val + 1)) ∧
        (((run).native B true).search l).event = some (t, i) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨2, hehead⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [ha0] using hhead.2.1
      · simpa only [ha0] using hhead.2.2.1
      · simpa only [ha0, relationScale, pow_zero, mul_one] using hhead.2.2.2
      · intro j hj; omega
      · intro j hj; omega
    | succ k ih =>
      intro hk
      obtain ⟨⟨i₀, he⟩, hx, hr, hW, hp, hf⟩ := ih (by omega)
      let j : Fin n := ⟨k, by omega⟩
      let b₁ := copiedMarks P c j (P.gates j).1
      let b₂ := copiedMarks P c j (P.gates j).2.1
      have hxx r (hrr : r ∈ Icc (a k) (a k + 1 / 5)) i :
          |(run).driver r.toNNReal (.inr (.inl i)) -
            (run).driver (a k).toNNReal (.inr (.inl i))| ≤ 1 / 1000 := by
        have hh := hξx k (by omega) r (by simpa only [← has] using hrr) i
        simpa only [a, Real.toNNReal_coe] using hh
      have hww r (hrr : r ∈ Icc (a k) (a k + 1 / 5)) i l :
          |(run).driver r.toNNReal (.inl (i, l)) -
            (run).driver (a k).toNNReal (.inl (i, l))| ≤ 1 / 1000 := by
        have hh := hξW k (by omega) r (by simpa only [← has] using hrr) i l
        simpa only [a, Real.toNNReal_coe] using hh
      have hu : ∀ r ∈ Ioc (a k) (a k + 1 / 5),
          (run).input r = PageDelivery.gateInput (100 * (1 + relationScale k)) b₁ b₂ := by
        have hh := input_on_gate P s hs G hG H ω hω B τ.coe_nonneg c j
          (by simpa only [j, a, blockClock, InWorld.blockClock, NNReal.coe_add, NNReal.coe_mul,
            NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
            Nat.cast_add, Nat.cast_one] using hab hk)
          hhead.1 (fun l hl ↦ by
            simpa only [a, blockClock, InWorld.blockClock, NNReal.coe_add, NNReal.coe_mul,
              NNReal.coe_natCast,
              NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Nat.cast_add, Nat.cast_one]
              using (hp l hl).1)
        simpa only [a, blockClock, InWorld.blockClock, NNReal.coe_add, NNReal.coe_mul,
          NNReal.coe_natCast,
          NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, inputScale, j, b₁, b₂] using hh
      have hbound r (hrr : r ∈ Ioc (a k) (a k + 1 / 5)) i :
          (run).input r i ≤ 10 * (100 * (1 + relationScale k)) := by
        rw [hu r hrr]
        have hR := relationScale_ge k
        cases b₁ <;> cases b₂ <;> fin_cases i <;> norm_num [PageDelivery.gateInput] <;> linarith
      obtain ⟨i, hi, hei⟩ := block_next_act P s hs G hG H (bank).world ω (ha k) (relationScale_ge k)
        b₁ b₂ hx hr hW hu hxx hww B he (by rw [← has]; exact hab hk)
      change (S.search (k + 1)).event = some (a k + 1 / 5, i) at hei
      have hci : c j = i := by
        dsimp only [c, j]
        rw [hei]
        rfl
      have hei' : (S.search (k + 1)).event = some (a (k + 1), c j) := by
        rw [hci, has]
        exact hei
      refine ⟨⟨c j, hei'⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro l
        rw [has]
        exact (block_activity_terminal P s hs G hG H (bank).world ω (ha k) hx hxx l).le.trans
          (by norm_num)
      · rw [has]
        exact block_trace P s hs G hG H (bank).world ω (ha k) (by linarith) hx hr hxx
      · intro l m
        have hh := block_relations P s hs G hG H (bank).world ω (ha k)
          (by linarith : a k ≤ a k + 1 / 5) (by linarith : a k + 1 / 5 - a k ≤ 1 / 5)
          (relationScale_ge k) hx hW hbound hxx hww l m
        have hR : relationScale (k + 1) = (103 / 100) * relationScale k := by
          simp only [relationScale, pow_succ]; ring
        rw [has, hR]
        exact hh.le
      · intro l hl
        by_cases hlk : l.val < k
        · exact hp l hlk
        · have hlj : l = j := Fin.ext (by dsimp [j]; omega)
          subst l
          exact ⟨hei', by rwa [hci]⟩
      · intro l hl
        by_cases hlk : l.val < k
        · exact hf l hlk
        · have hlj : l = j := Fin.ext (by dsimp [j]; omega)
          subst l
          rw [has]
          exact block_native_focus P s hs G hG H (bank).world ω (ha k) (relationScale_ge k)
            b₁ b₂ hx hr hW hu hxx hww B (by rw [← has]; exact hab hk)
  obtain ⟨_, _, _, _, hp, hf⟩ := induction_step n le_rfl
  intro j
  have hm := copiedMarks_eq_ideal P c j.isLt.le (fun l hl ↦
    (hp l (hl.trans j.isLt)).2)
  refine ⟨⟨c j, (hp j j.isLt).1, ?_⟩, hf j j.isLt⟩
  have hd := correct_decodes _ _ (c j) (hp j j.isLt).2
  rwa [hm] at hd

end
end MindFormal.PageBank
