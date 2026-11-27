import MindFormal.Example.A617PaperConsumers.NOREntry
import MindFormal.Example.A617PaperConsumers.NORGateRouting

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N M n : ℕ}
  (hN : 5 ≤ N) (s : ℝ) (hs : 0 < s) (P : PageBank.Program M n)
  (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B) (H : ℝ≥0)

def blockClock (k : ℕ) (ω : Ω) : ℝ≥0 :=
  releaseBlockClock ((experiment hN s hs P B hB H).supportHistory ω) k

theorem blockClock_succ (k : ℕ) (ω : Ω) :
    blockClock hN s hs P B hB H (k + 1) ω = blockClock hN s hs P B hB H k ω + 1 / 5 :=
  releaseBlockClock_succ _ k

theorem blockClock_bound (k : ℕ) (ω : Ω) :
    blockClock hN s hs P B hB H k ω ≤ 1 / 100 + k * (1 / 5) := releaseBlockClock_bound _ k

theorem blockClock_stopping (k : ℕ) : IsStoppingTime B.filtration
    (fun ω ↦ (blockClock hN s hs P B hB H k ω : WithTop ℝ≥0)) :=
  releaseBlockClock_stopping (experiment hN s hs P B hB H) k

variable (ω : Ω)
local notation "bank" => experiment hN s hs P B hB H
local notation "run" => StateExperiment.supportHistory (experiment hN s hs P B hB H) ω

/-- The copied marks are the actual native labels; both input bits and the
program's ideal interpretation are derived from their finite history. -/
def programCorrect (D : ℝ≥0) : Prop := ∀ j : Fin n,
  (∃ i, (((run).native D false).search (j.val + 1)).event =
    some ((blockClock hN s hs P B hB H (j.val + 1) ω : ℝ), i) ∧
    (i == label hN 2) = !(PageBank.idealMarks P j (P.gates j).1 ||
      PageBank.idealMarks P j (P.gates j).2.1)) ∧
  ∃ k t i, t ∈ Icc ((blockClock hN s hs P B hB H j ω : ℝ) + 1 / 10)
    (blockClock hN s hs P B hB H (j.val + 1) ω : ℝ) ∧
    (((run).native D true).search k).event = some (t, i)

theorem program_enclosed (D : ℝ≥0) (hD : (1 / 100 : ℝ) + n * (1 / 5) ≤ D)
    (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (hready : ω ∈ headerReady hN s hs P B hB H)
    (hξx : ∀ k < n, ∀ r ∈ Icc (blockClock hN s hs P B hB H k ω : ℝ)
      (blockClock hN s hs P B hB H (k + 1) ω : ℝ), ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i)) -
        (run).driver (blockClock hN s hs P B hB H k ω) (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ k < n, ∀ r ∈ Icc (blockClock hN s hs P B hB H k ω : ℝ)
      (blockClock hN s hs P B hB H (k + 1) ω : ℝ), ∀ i j,
      |(run).driver r.toNNReal (.inl (i, j)) -
        (run).driver (blockClock hN s hs P B hB H k ω) (.inl (i, j))| ≤ 1 / 1000) :
    programCorrect hN s hs P B hB H ω D ∧
      ((run).path (blockClock hN s hs P B hB H n ω)) ∈ boundsRegion N (relationScale n) := by
  let τ := cappedFirstAct (run)
  let a (k : ℕ) : ℝ := blockClock hN s hs P B hB H k ω
  let S := (run).native D false
  let c (j : Fin n) : Fin N := ((S.search (j.val + 1)).event).elim (label hN 0) Prod.snd
  have ha k : 0 ≤ a k := (blockClock hN s hs P B hB H k ω).coe_nonneg
  have ha0 : a 0 = τ := by simp [a, blockClock, releaseBlockClock, τ]
  have has k : a (k + 1) = a k + 1 / 5 := by
    simp only [a, blockClock, releaseBlockClock_succ, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
  have hab {k : ℕ} (hk : k ≤ n) : a k ≤ D := by
    have hh : a k ≤ 1 / 100 + k * (1 / 5) := releaseBlockClock_bound (run) k
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have hhead := headerReady_native hN s hs P B hB H ω hready D (by
    have hh := hab (k := 0) (Nat.zero_le n)
    rw [ha0] at hh
    exact_mod_cast hh)
  have hehead : (S.search 0).event = some (a 0, label hN 2) := by
    rw [ha0]; exact hhead.1
  have hpause : (run).pause false = (1 / 5 : ℝ) := by
    change (mind hN s).pause false = _
    norm_num [mind, base, RationalMind.toInstance]
  have hfocus : (run).pause true = (1 / 10 : ℝ) := by
    change (mind hN s).pause true = _
    norm_num [mind, base, RationalMind.toInstance]
  have induction_step : ∀ k, k ≤ n →
      (∃ i, (S.search k).event = some (a k, i)) ∧
      (∀ i, mindActivity ((run).state (a k)) i ≤ 91 / 100) ∧
      (∀ i, mindTrace ((run).state (a k)) i () ≤ 1) ∧
      (∀ i j, |mindRelation ((run).state (a k)) i j| ≤ relationScale k) ∧
      (∀ j : Fin n, j.val < k →
        (S.search (j.val + 1)).event = some (a (j.val + 1), c j) ∧
        correct hN (PageBank.copiedMarks P (toGate ∘ c) j (P.gates j).1)
          (PageBank.copiedMarks P (toGate ∘ c) j (P.gates j).2.1) (c j)) ∧
      ∀ j : Fin n, j.val < k → ∃ l t i, t ∈ Icc (a j + 1 / 10) (a (j.val + 1)) ∧
        (((run).native D true).search l).event = some (t, i) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨label hN 2, hehead⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [ha0] using hhead.2.1
      · simpa only [ha0] using hhead.2.2.1
      · simpa only [ha0, relationScale, pow_zero, mul_one] using hhead.2.2.2
      · intro j hj; omega
      · intro j hj; omega
    | succ k ih =>
      intro hk
      obtain ⟨⟨i₀, he⟩, hx, hr, hW, hp, hf⟩ := ih (by omega)
      let j : Fin n := ⟨k, by omega⟩
      let b₁ := PageBank.copiedMarks P (toGate ∘ c) j (P.gates j).1
      let b₂ := PageBank.copiedMarks P (toGate ∘ c) j (P.gates j).2.1
      have hxx r (hrr : r ∈ Icc (a k) (a k + 1 / 5)) i :
          |(run).driver r.toNNReal (.inr (.inl i)) -
            (run).driver (a k).toNNReal (.inr (.inl i))| ≤ 1 / 1000 := by
        have hh := hξx k (by omega) r (by simpa only [ ← has] using hrr) i
        simpa only [a, Real.toNNReal_coe] using hh
      have hww r (hrr : r ∈ Icc (a k) (a k + 1 / 5)) i l :
          |(run).driver r.toNNReal (.inl (i, l)) -
            (run).driver (a k).toNNReal (.inl (i, l))| ≤ 1 / 1000 := by
        have hh := hξW k (by omega) r (by simpa only [ ← has] using hrr) i l
        simpa only [a, Real.toNNReal_coe] using hh
      have hinput := input_on_gate hN s hs P B hB H ω hω D τ.coe_nonneg c j
        (by simpa only [j, a, blockClock, releaseBlockClock, NNReal.coe_add, NNReal.coe_mul,
          NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
          Nat.cast_add, Nat.cast_one] using hab hk)
        hhead.1 (fun l hl ↦ by
          simpa only [a, blockClock, releaseBlockClock, NNReal.coe_add, NNReal.coe_mul,
            NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
            Nat.cast_add, Nat.cast_one] using (hp l hl).1)
      have hi := hinput
      simp only [inputScale, j] at hi
      have hu : ∀ r ∈ Ioc (a k) (a k + 1 / 5), ∀ i,
          (run).input r i ≤ N ^ 2 * (1000 * (1 + relationScale k)) := by
        simpa only [a, blockClock, releaseBlockClock, NNReal.coe_add, NNReal.coe_mul,
          NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, j] using hi.1
      have hret : ∀ r ∈ Ioc (a k) (a k + 1 / 5), ∀ i,
          |(run).input r i - display hN (100 * N ^ 2 * (1 + relationScale k)) b₁ b₂ i| ≤ 1 := by
        simpa only [a, blockClock, releaseBlockClock, NNReal.coe_add, NNReal.coe_mul,
          NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, j, b₁, b₂] using
              hi.2
      obtain ⟨i, hi, hei⟩ := block_next_act hN s (run) rfl (ha k) (relationScale_ge k)
        b₁ b₂ hx hr hW hu hret hxx hww rfl hpause D he (by rw [ ← has]; exact hab hk)
      change (S.search (k + 1)).event = some (a k + 1 / 5, i) at hei
      have hci : c j = i := by dsimp only [c, j]; rw [hei]; rfl
      have hei' : (S.search (k + 1)).event = some (a (k + 1), c j) := by
        rw [hci, has]; exact hei
      refine ⟨⟨c j, hei'⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro l
        rw [has]
        exact (block_activity_terminal hN s (run) rfl (ha k) hx hxx l).le
      · rw [has]
        exact block_trace hN s (run) rfl (ha k) (by linarith) hx hr hxx
      · intro l m
        have hh := block_relations hN s (run) rfl (ha k)
          (by linarith : a k ≤ a k + 1 / 5) (by linarith : a k + 1 / 5 - a k ≤ 1 / 5)
          (relationScale_ge k) hx hr hW hu hxx hww l m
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
          exact block_native_focus hN s (run) rfl (ha k) (relationScale_ge k)
            b₁ b₂ hx hr hW hu hret hxx hww rfl hfocus D (by rw [ ← has]; exact hab hk)
  obtain ⟨_, hx, hr, hW, hp, hf⟩ := induction_step n le_rfl
  have hcorrect (j : Fin n) : PageBank.correct
      (PageBank.copiedMarks P (toGate ∘ c) j (P.gates j).1)
      (PageBank.copiedMarks P (toGate ∘ c) j (P.gates j).2.1) (toGate (c j)) := by
    obtain ⟨i, hi, hgood⟩ := (hp j j.isLt).2
    rw [ ← hi, toGate_label]
    exact hgood
  have hbound : ((run).path (blockClock hN s hs P B hB H n ω)) ∈
      boundsRegion N (relationScale n) := by
    have hstate : (run).state (a n) =
        ((run).path (blockClock hN s hs P B hB H n ω)).val := by
      simp only [a, PhysicalGlobalData.state, PhysicalGlobalData.realPath,
        ContinuousMap.coe_mk, Real.toNNReal_coe]
    unfold boundsRegion
    simpa only [mem_ofPred_eq, ← hstate] using And.intro hx (And.intro hr hW)
  refine ⟨?_, hbound⟩
  intro j
  have hm := PageBank.copiedMarks_eq_ideal P (toGate ∘ c) j.isLt.le
    (fun l _ ↦ hcorrect l)
  refine ⟨⟨c j, (hp j j.isLt).1, ?_⟩, hf j j.isLt⟩
  have hd := correct_decodes hN _ _ (c j) (hp j j.isLt).2
  rwa [hm] at hd

theorem program_path (D : ℝ≥0) (hD : (1 / 100 : ℝ) + n * (1 / 5) ≤ D)
    (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (hready : ω ∈ headerReady hN s hs P B hB H)
    (hξx : ∀ k < n, ∀ r ∈ Icc (blockClock hN s hs P B hB H k ω : ℝ)
      (blockClock hN s hs P B hB H (k + 1) ω : ℝ), ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i)) -
        (run).driver (blockClock hN s hs P B hB H k ω) (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ k < n, ∀ r ∈ Icc (blockClock hN s hs P B hB H k ω : ℝ)
      (blockClock hN s hs P B hB H (k + 1) ω : ℝ), ∀ i j,
      |(run).driver r.toNNReal (.inl (i, j)) -
        (run).driver (blockClock hN s hs P B hB H k ω) (.inl (i, j))| ≤ 1 / 1000) :
    programCorrect hN s hs P B hB H ω D :=
  (program_enclosed hN s hs P B hB H ω D hD hω hready hξx hξW).1

end
end MindFormal.A617PaperConsumers.Moving.NOR
