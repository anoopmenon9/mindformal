import MindFormal.Example.A705SupportPrograms.SharedInduction

set_option linter.style.header false
set_option linter.style.longLine false

/-! The 197-gate induction on the tube: gate `k` presents the reference operands at scale
`A_k = 100(1 + R_k)`, enters with `x ≤ .91`, `r ≤ 1`, `|W| ≤ R_k`, and its aperture's stored bit is
the reference NOR; the last stored bit is the program's answer. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

open A617PaperConsumers.Formation (Billed billedRow valueRow ValueRows port)

theorem runEnvelope_ge (k : ℕ) : 5 ≤ runEnvelope k := by
  unfold runEnvelope
  have : (1 : ℝ) ≤ (104 / 100) ^ k := one_le_pow₀ (by norm_num)
  linarith

theorem runScale_mono {i j : ℕ} (h : i ≤ j) : runScale i ≤ runScale j := by
  unfold runScale runEnvelope
  have : (104 / 100 : ℝ) ^ i ≤ (104 / 100) ^ j := pow_le_pow_right₀ (by norm_num) h
  nlinarith

theorem storeMenu_le_scale (x : ℕ) (k : Fin 198) (v : View) (i : Fin 6) :
    storeMenu x k v i ≤ 10 * runScale k.val := by
  have h0 := runScale_pos k.val
  unfold storeMenu
  split_ifs <;> linarith

/-- A time in `[0, 49.25)` lies in the gate `⌊4t⌋`. -/
theorem gateOf_le {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (htm : t ≤ (m : ℝ) / 4) : (gateOf t).val ≤ m := by
  by_cases hex : ∃ k : Fin 197, t ∈ Ico ((k.val : ℝ) / 4) ((k.val + 1 : ℝ) / 4)
  · obtain ⟨k, hk⟩ := hex
    rw [gateOf_eq k hk]
    have : (k.val : ℝ) ≤ m := by linarith [hk.1]
    simp only [Fin.val_castSucc]
    exact_mod_cast this
  · push Not at hex
    have h197 : gateOf t = 197 := by
      unfold gateOf
      apply firstWindow_none
      intro w hw
      obtain ⟨k', -, rfl⟩ := List.mem_map.mp hw
      exact hex k'
    rw [h197]
    by_contra hlt
    push Not at hlt
    let j := ⌊4 * t⌋₊
    have hj1 : (j : ℝ) ≤ 4 * t := Nat.floor_le (by linarith)
    have hj2 : 4 * t < j + 1 := Nat.lt_floor_add_one _
    have hm : (m : ℝ) < 197 := by
      have : (m : ℕ) < 197 := by simpa using hlt
      exact_mod_cast this
    have hj197 : j < 197 := by
      have : (j : ℝ) < 197 := by linarith
      exact_mod_cast this
    exact hex ⟨j, hj197⟩ ⟨by simp only; linarith, by simp only; linarith⟩

theorem storeReg_eq_ref {x : ℕ} {k : ℕ} {bits : Fin 197 → Bool}
    (h : ∀ j : Fin 197, j.val < k → bits j = refBit x j.val) {r : ℕ} (hr : r < 11 + k) :
    storeReg x bits r = refReg x r := by
  simp only [refReg, storeReg]
  split_ifs with h0 h1 h2 h3
  · rfl
  · rfl
  · rfl
  · exact h ⟨r - 11, h3⟩ (by simp only; omega)
  · rfl

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
variable {x : ℕ} (hx : x < 512) {ω : Ω}
  (hgood : (runtimeExperiment B hB x).own.data.toPhysicalNoiseData.Good ω)
  (htube : ∀ r ∈ Icc (0 : ℝ) runHorizon, ∀ d : Billed,
    |((runtimeExperiment B hB x).supportHistory ω).driver r.toNNReal (billedRow d)| ≤ 1 / 2000)

local notation "G" => StateExperiment.supportHistory (runtimeExperiment B hB x) ω

theorem horizon_val : (runHorizon : ℝ) = 197 / 4 := by norm_num [runHorizon]

include hx hgood htube in
/-- One certified gate. -/
theorem gate_step (k : ℕ) (hk : k < 197)
    (hbits : ∀ j : Fin 197, j.val < k → decodeGate (view (runRecord B hB x ω)) j = refBit x j.val)
    (hx0 : ∀ i, (G).x ((k : ℝ) / 4) i ≤ 91 / 100) (hr0 : ∀ i, (G).r ((k : ℝ) / 4) i () ≤ 1)
    (hW0 : ∀ i j, |(G).W ((k : ℝ) / 4) i j| ≤ runEnvelope k) :
    decodeGate (view (runRecord B hB x ω)) ⟨k, hk⟩ = refBit x k ∧
    (∀ i, (G).x (((k + 1 : ℕ) : ℝ) / 4) i ≤ 91 / 100) ∧ (∀ i, (G).r (((k + 1 : ℕ) : ℝ) / 4) i () ≤ 1) ∧
    (∀ i j, |(G).W (((k + 1 : ℕ) : ℝ) / 4) i j| ≤ runEnvelope (k + 1)) := by
  have hH := horizon_val
  set a : ℝ := (k : ℝ) / 4 with ha_def
  have ha : 0 ≤ a := by positivity
  have hend : (((k + 1 : ℕ) : ℝ) / 4) = a + 1 / 4 := by push_cast; ring
  have hkR : (k : ℝ) + 1 ≤ 197 := by exact_mod_cast hk
  have hendH : a + 1 / 4 ≤ runHorizon := by rw [hH]; linarith
  have hR := runEnvelope_ge k
  let b₁ := refReg x (runtimeGates.getD k (0, 0)).1
  let b₂ := refReg x (runtimeGates.getD k (0, 0)).2
  have hcaus := runtimeGates_causal k hk
  -- the presented operands are the reference operands
  have hu : ∀ t ∈ Ico a (a + 1 / 4), (G).input t = gateInput6 (100 * (1 + runEnvelope k)) b₁ b₂ := by
    intro t ht
    rw [run_input B hB hgood ⟨ha.trans ht.1, ht.2.le.trans hendH⟩]
    have hgate : gateOf t = (⟨k, hk⟩ : Fin 197).castSucc :=
      gateOf_eq ⟨k, hk⟩ ⟨ht.1, by simp only; linarith [ht.2]⟩
    have hdec : ∀ j : Fin 197, j.val < k →
        decodeGate (view (actionPast t (runRecord B hB x ω))) j = refBit x j.val := by
      intro j hj
      rw [past_decode _ j (by
        have : (j.val : ℝ) + 1 ≤ k := by exact_mod_cast hj
        linarith [ht.1])]
      exact hbits j hj
    have h1 := storeReg_eq_ref hdec hcaus.1
    have h2 := storeReg_eq_ref hdec hcaus.2
    rw [hgate]
    funext i
    simp only [storeMenu, storeOperands, Fin.val_castSucc, hk, ite_true, h1, h2, gateInput6, runScale]
    rfl
  have hU : ∀ t ∈ Ioc a (a + 1 / 4), ∀ i, (G).input t i ≤ 10 * (100 * (1 + (104 / 100) * runEnvelope k)) := by
    intro t ht i
    rw [run_input B hB hgood ⟨ha.trans ht.1.le, ht.2.trans hendH⟩]
    have hle := gateOf_le (t := t) (by linarith [ht.1]) (m := k + 1) (by push_cast; linarith [ht.2])
    have hs := storeMenu_le_scale x (gateOf t) (view (actionPast t (runRecord B hB x ω))) i
    have hm := runScale_mono hle
    have hsc : runScale (k + 1) = 100 * (1 + (104 / 100) * runEnvelope k) := by
      unfold runScale runEnvelope; rw [pow_succ]; ring
    linarith
  have hv : ∀ t ∈ Icc a (a + 1 / 4), ∀ i b, |(G).v t i b ()| ≤ 1 / 1000 :=
    fun t ht i b ↦ (run_caps B hB hgood htube ⟨ha.trans ht.1, ht.2.trans hendH⟩ i).2 b
  have hξx : ∀ t ∈ Icc a (a + 1 / 4), ∀ i,
      |(G).driver t.toNNReal (.inr (.inl i)) - (G).driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000 :=
    fun t ht i ↦ run_increment B hB htube ha ht.1 (ht.2.trans hendH) (.inr (.inl i))
  have hξW : ∀ t ∈ Icc a (a + 1 / 4), ∀ i j,
      |(G).driver t.toNNReal (.inl (i, j)) - (G).driver a.toNNReal (.inl (i, j))| ≤ 1 / 1000 :=
    fun t ht i j ↦ run_increment B hB htube ha ht.1 (ht.2.trans hendH) (.inl (i, j))
  -- the stored bit
  have hdecode : decodeGate (view (runRecord B hB x ω)) ⟨k, hk⟩ = refBit x k := by
    obtain ⟨c, hc, hd⟩ := decode_of_acts (runRecord B hB x ω) ⟨k, hk⟩ (correct6 b₁ b₂)
      (by
        intro s c hc ha'
        have hslot := run_slot B hB (x := x) (ω := ω) s.val
        rcases he : ((((runtimeExperiment B hB x).supportHistory ω).native runHorizon false).search
          s.val).event with _ | ⟨τ, i⟩
        · rw [he] at hslot; rw [hslot] at hc; simp [emptyActionSlot] at hc
        · rw [he] at hslot
          rw [hslot] at hc ha'
          simp only [Sum.inl.injEq] at hc
          subst hc
          have hm := apertureOf_mem ha'
          exact block_acts_correct (G) rfl rfl ha hR b₁ b₂ hx0 hr0 hW0 hv hu hU hξx hξW runHorizon he
            ⟨by simp only at hm; linarith [hm.1], by simp only at hm; linarith [hm.2]⟩)
      (by
        obtain ⟨m, τ, i, he, hτ⟩ := block_act_exists (G) rfl rfl (run_pause B hB) ha hR b₁ b₂ hx0 hr0
          hW0 hv hu hU hξx hξW runHorizon hendH
        have htime := A705SupportPrograms.Page.event_time_ge (((G).native runHorizon false)) m τ i he
        have hp : (G).pause false = 1 / 5 := run_pause B hB
        rw [hp] at htime
        have hm300 : m < slotCount := by
          have : (m : ℝ) * (1 / 5) ≤ 197 / 4 := by linarith [hτ.2]
          have : (m : ℝ) < 300 := by linarith
          exact_mod_cast this
        refine ⟨⟨m, hm300⟩, i, ?_, ?_⟩
        · rw [run_slot B hB (x := x) (ω := ω) m, he]
        · rw [run_slot B hB (x := x) (ω := ω) m, he]
          exact apertureOf_eq ⟨k, hk⟩ ⟨by simp only; linarith [hτ.1], by simp only; linarith [hτ.2]⟩)
    rw [hd, correct6_decode hc, refBit_nor hx hk]
  refine ⟨hdecode, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [hend]; exact block_activity_terminal (G) rfl ha hx0 hξx i
  · rw [hend]; exact block_trace (G) rfl ha hx0 hr0 hξx ⟨by linarith, le_rfl⟩ i
  · rw [hend]
    have h := block_relations (G) rfl ha hR hx0 hr0 hW0 hU hξx hξW ⟨by linarith, le_rfl⟩ i j
    have hs : runEnvelope (k + 1) = (104 / 100) * runEnvelope k := by
      unfold runEnvelope; rw [pow_succ]; ring
    rw [hs]; exact h.le

include hx hgood htube in
/-- The induction over all 197 gates. -/
theorem gates_induction : ∀ k ≤ 197,
    (∀ j : Fin 197, j.val < k → decodeGate (view (runRecord B hB x ω)) j = refBit x j.val) ∧
    (∀ i, (G).x ((k : ℝ) / 4) i ≤ 91 / 100) ∧ (∀ i, (G).r ((k : ℝ) / 4) i () ≤ 1) ∧
    (∀ i j, |(G).W ((k : ℝ) / 4) i j| ≤ runEnvelope k) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · simp only [Nat.cast_zero, zero_div]
      rw [start_activity (G) (run_start B hB)]; norm_num
    · simp only [Nat.cast_zero, zero_div]
      rw [start_trace (G) (run_start B hB)]; norm_num
    · simp only [Nat.cast_zero, zero_div]
      rw [start_relation (G) (run_start B hB)]
      have h5 : (5 : ℝ) ≤ runEnvelope 0 := runEnvelope_ge 0
      unfold A617PaperConsumers.Formation.initialRelation
      split_ifs <;> norm_num <;> linarith
  | succ k ih =>
    obtain ⟨hb, hx0, hr0, hW0⟩ := ih (by omega)
    obtain ⟨hd, hx1, hr1, hW1⟩ := gate_step B hB hx hgood htube k (by omega) hb hx0 hr0 hW0
    refine ⟨fun j hj ↦ ?_, hx1, hr1, hW1⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact hb j hlt
    · have hj' : j = ⟨k, by omega⟩ := Fin.ext heq
      rw [hj']
      exact hd

include hx hgood htube in
/-- On the tube the run's record holds the program's answer. -/
theorem runAnswer_eq : runAnswer B hB x ω = runtimeAnswer x := by
  have h := (gates_induction B hB hx hgood htube 197 le_rfl).1 ⟨196, by norm_num⟩ (by norm_num)
  unfold runAnswer
  rw [runtimeAnswer_eq]
  exact h

end
end MindFormal.A705SupportPrograms.Shared
