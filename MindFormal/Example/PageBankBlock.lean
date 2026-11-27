import MindFormal.Example.PageBankHeader
import MindFormal.Run.NativeWindow
set_option linter.style.header false

/-! Actual target, activity and native-score margins on an arbitrary gate block. -/
namespace MindFormal.PageBank
noncomputable section
open Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
  (H : ℝ≥0) (W : ConstructedWorld (PageFamily.mind (parameters s hs)) G) (ω : Ω)

local notation "run" => StateExperiment.supportHistory (experimentWorld P s hs G hG H W) ω

variable {a R : ℝ} (ha : 0 ≤ a) (hR : 5 ≤ R) (b₁ b₂ : Bool)
  (hx : ∀ i, mindActivity (((experimentWorld P s hs G hG H W).supportHistory ω).state a) i ≤ 91
    / 100)
  (hr : ∀ i, mindTrace (((experimentWorld P s hs G hG H W).supportHistory ω).state a) i () ≤ 1)
  (hW : ∀ i j, |mindRelation (((experimentWorld P s hs G hG H W).supportHistory ω).state a) i j|
    ≤ R)
  (hu : ∀ r ∈ Ioc a (a + 1 / 5),
    ((experimentWorld P s hs G hG H W).supportHistory ω).input r =
      PageDelivery.gateInput (100 * (1 + R)) b₁ b₂)
  (hξx : ∀ r ∈ Icc a (a + 1 / 5), ∀ i,
    |((experimentWorld P s hs G hG H W).supportHistory ω).driver r.toNNReal (.inr (.inl i)) -
      ((experimentWorld P s hs G hG H W).supportHistory ω).driver a.toNNReal (.inr (.inl i))| ≤
        1 / 1000)
  (hξW : ∀ r ∈ Icc a (a + 1 / 5), ∀ i j,
    |((experimentWorld P s hs G hG H W).supportHistory ω).driver r.toNNReal (.inl (i, j)) -
      ((experimentWorld P s hs G hG H W).supportHistory ω).driver a.toNNReal (.inl (i, j))| ≤ 1
        / 1000)

include ha hR hx hr hW hu hξx hξW

/-- The full original noisy gate has the printed strict correct-target
bounds and exactly zero wrong targets throughout (a,a+.2]. -/
theorem block_targets : ∀ t ∈ Ioc a (a + 1 / 5),
    (∀ i, correct b₁ b₂ i → targetFloor b₁ b₂ < (run).target i t) ∧
    ∀ i, ¬ correct b₁ b₂ i → (run).target i t = 0 := by
  intro t ht
  have hxx r (hrr : r ∈ Icc a t) i := hξx r ⟨hrr.1, hrr.2.trans ht.2⟩ i
  have hww r (hrr : r ∈ Icc a t) i j := hξW r ⟨hrr.1, hrr.2.trans ht.2⟩ i j
  have hin r (hrr : r ∈ Ioc a t) i : (run).input r i ≤ 10 * (100 * (1 + R)) := by
    rw [hu r ⟨hrr.1, hrr.2.trans ht.2⟩]
    cases b₁ <;> cases b₂ <;> fin_cases i <;> norm_num [PageDelivery.gateInput] <;> linarith
  have hxx' i : mindActivity ((run).state t) i ≤ 1 :=
    (block_activity P s hs G hG H W ω ha ht.1.le hx hxx i).trans (by norm_num)
  have hrr' := block_trace P s hs G hG H W ω ha ht.1.le hx hr hxx
  have hww' i j : |mindRelation ((run).state t) i j| ≤ (103 / 100) * R :=
    (block_relations P s hs G hG H W ω ha ht.1.le (by linarith [ht.2]) hR
      hx hW hin hxx hww i j).le
  let J := assembledInputs (run).data ((run).input t) ((run).pulse t) ((run).state t)
  have hJ : 0 ≤ J := fun i ↦ (run).data.transform.nonneg _
  have hp i : |J i - PageDelivery.gateInput (100 * (1 + R)) b₁ b₂ i| ≤
      (31 / 1000) * (100 * (1 + R)) := by
    rw [← hu t ht]
    exact (input_perturbation hs ((run).state t) ((run).input t) ((run).pulse t)
      ((run).realPath t).property hxx' hrr' hww' ((run).input_nonneg t)
      ((run).pulse_mem t) i).trans (raw_allowance hR).le
  exact ⟨gate_target_correct (by linarith) b₁ b₂ J hJ hp,
    gate_target_wrong (by linarith) b₁ b₂ J hJ hp⟩

/-- Correct activity admits the same lower envelope for all four patterns,
from every physical entering state allowed by the induction. -/
theorem block_correct_lower {t : ℝ} (ht : t ∈ Icc a (a + 1 / 5))
    (i : Fin 3) (hi : correct b₁ b₂ i) :
    (37 / 100 : ℝ) * (1 - Real.exp (-100 * (t - a))) - 2 / 1000 ≤
      mindActivity ((run).state t) i := by
  have htarg := block_targets P s hs G hG H W ω ha hR b₁ b₂ hx hr hW hu hξx hξW
  have hb := ((run).activity_from_bounds i ha ht.1 (lo := 37 / 100) (hi := 9 / 10)
    (b := 1 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r hrr ↦ ⟨((targetFloor_gt b₁ b₂).trans
      ((htarg r ⟨hrr.1, hrr.2.trans ht.2⟩).1 i hi)).le, by
        have hh := ((run).target_bounds i r).2
        change (run).target i r < 1 - (1 / 10 : ℝ) at hh
        linarith⟩)
    (fun r hrr ↦ hξx r ⟨hrr.1, hrr.2.trans ht.2⟩ i)).1
  change (37 / 100 : ℝ) + (mindActivity ((run).state a) i - 37 / 100) *
    Real.exp (-(100 : ℝ) * (t - a)) - 2 * (1 / 1000) ≤ _ at hb
  have hn : 0 ≤ mindActivity ((run).state a) i := ((run).realPath a).property.1 i
  nlinarith [mul_nonneg hn (Real.exp_pos (-(100 : ℝ) * (t - a))).le]

/-- Every correct label is aware and exceeds both native score margins
throughout the last half of the block. -/
theorem block_focus_scores {t : ℝ} (ht : t ∈ Icc (a + 1 / 10) (a + 1 / 5))
    (i : Fin 3) (hi : correct b₁ b₂ i) :
    (3679 / 10000 : ℝ) < mindActivity ((run).state t) i ∧
    (3659 / 10000 : ℝ) < (run).reads.attention (physicalReadState i ((run).realPath t)) ∧
    (3659 / 10000 : ℝ) < (run).reads.output (physicalReadState i ((run).realPath t)) := by
  have hb := block_correct_lower P s hs G hG H W ω ha hR b₁ b₂ hx hr hW hu hξx hξW
    ⟨by linarith [ht.1], ht.2⟩ i hi
  have he : Real.exp (-(100 : ℝ) * (t - a)) ≤ Real.exp (-10) :=
    Real.exp_le_exp.mpr (by linarith [ht.1])
  have hy := (abs_lt.mp (native_score_error P s hs G hG H W ω t i).1).1
  have ho := (abs_lt.mp (native_score_error P s hs G hG H W ω t i).2).1
  exact ⟨by linarith [score_numbers.2.1], by linarith [score_numbers.2.2.1],
    by linarith [score_numbers.2.2.1]⟩

/-- At the next release every correct output exceeds .3639 and every
wrong output is below .005. These are the actual native reads. -/
theorem block_action_scores :
    (∀ i, correct b₁ b₂ i → (3639 / 10000 : ℝ) <
      (run).reads.output (physicalReadState i ((run).realPath (a + 1 / 5)))) ∧
    ∀ i, ¬ correct b₁ b₂ i →
      (run).reads.output (physicalReadState i ((run).realPath (a + 1 / 5))) < 5 / 1000 := by
  constructor
  · intro i hi
    have hb := block_correct_lower P s hs G hG H W ω ha hR b₁ b₂ hx hr hW hu hξx hξW
      ⟨by linarith, le_rfl⟩ i hi
    rw [show -(100 : ℝ) * (a + 1 / 5 - a) = -20 by ring] at hb
    have he := (abs_lt.mp (native_score_error P s hs G hG H W ω (a + 1 / 5) i).2).1
    linarith [score_numbers.2.2.2.1]
  · intro i hi
    have htarg := block_targets P s hs G hG H W ω ha hR b₁ b₂ hx hr hW hu hξx hξW
    have hb := ((run).activity_from_bounds i ha (by linarith : a ≤ a + 1 / 5)
      (lo := 0) (hi := 0) (b := 1 / 1000)
      (by norm_num) (by norm_num) le_rfl (by norm_num)
      (fun r hrr ↦ by rw [(htarg r hrr).2 i hi]; exact ⟨le_rfl, le_rfl⟩)
      (fun r hrr ↦ hξx r hrr i)).2
    change _ ≤ 0 + (mindActivity ((run).state a) i - 0) *
      Real.exp (-(100 : ℝ) * (a + 1 / 5 - a)) + 2 * (1 / 1000) at hb
    rw [show -(100 : ℝ) * (a + 1 / 5 - a) = -20 by ring] at hb
    have hex := mul_le_mul_of_nonneg_right (hx i) (Real.exp_pos (-20)).le
    have he := (abs_lt.mp (native_score_error P s hs G hG H W ω (a + 1 / 5) i).2).2
    linarith [score_numbers.2.2.2.2]

/-- A certified block following an actual native act produces a correct
native act at exactly its next release. The release law is derived from the
original schedule; qualification and the two-label 11 case are proved above. -/
theorem block_next_act (B : ℝ≥0) {k : ℕ} {i₀ : Fin 3}
    (he : (((run).native B false).search k).event = some (a, i₀))
    (hB : a + 1 / 5 ≤ B) :
    ∃ i, correct b₁ b₂ i ∧
      (((run).native B false).search (k + 1)).event = some (a + 1 / 5, i) := by
  let S := (run).native B false
  have hrel : S.release (k + 1) = a + 1 / 5 := S.next_release k a i₀ he
  have hm := block_action_scores P s hs G hG H W ω ha hR b₁ b₂ hx hr hW hu hξx hξW
  have hh := native_release_in_set (S.search (k + 1)) {i | correct b₁ b₂ i}
    (by rw [hrel]; exact hB) (by
      obtain ⟨i, hi⟩ := correct_exists b₁ b₂
      refine ⟨i, hi, ?_⟩
      rw [hrel]
      change 0 ≤ (run).reads.output (physicalReadState i ((run).realPath (a + 1 / 5))) -
        (3 / 10 : ℝ)
      linarith [hm.1 i hi]) (by
      intro i hi
      rw [hrel]
      change (run).reads.output (physicalReadState i ((run).realPath (a + 1 / 5))) -
        (3 / 10 : ℝ) < 0
      linarith [hm.2 i hi])
  simpa only [hrel, mem_ofPred_eq] using hh

/-- Every certified gate block contains a native focus event. The .05 pause
is handled even if a prior focus window overlaps the block. -/
theorem block_native_focus (B : ℝ≥0) (hB : a + 1 / 5 ≤ B) :
    ∃ k t i, t ∈ Icc (a + 1 / 10) (a + 1 / 5) ∧
      (((run).native B true).search k).event = some (t, i) := by
  obtain ⟨i, hi⟩ := correct_exists b₁ b₂
  apply native_event_in_window ((run).native B true) (by linarith)
    (show a + 1 / 10 + (run).pause true ≤ a + 1 / 5 from by
      change a + 1 / 10 + 1 / 20 ≤ a + 1 / 5
      linarith) hB i
  intro t ht
  have hh := block_focus_scores P s hs G hG H W ω ha hR b₁ b₂ hx hr hW hu hξx hξW ht i hi
  change 0 ≤ min (mindActivity ((run).state t) i - (3 / 20 : ℝ))
    ((run).reads.attention (physicalReadState i ((run).realPath t)) - (1 / 5 : ℝ))
  exact le_min (by linarith [hh.1]) (by linarith [hh.2.1])

end
end MindFormal.PageBank
