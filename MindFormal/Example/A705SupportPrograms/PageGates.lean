import MindFormal.Example.A705SupportPrograms.PageLearn
import MindFormal.Example.PageBankBlock

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7 part 3 on the lesson world: after the learned probe act, the chosen record's interface
presents its requested gates at scales `U_j = 100(1 + 46(1.03)^j)`, and on the block certificates
every native act at the next release returns the NOR of its presented operands (the 25.1 bank's
block lemmas at the entering bound `46(1.03)^j`). -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The reference returned bits of an interface: each the NOR of the operands it presents after
the earlier reference bits. -/
def refBits (I : Interface) : ℕ → List Bool
  | 0 => []
  | m + 1 => refBits I m ++ [!((I.operands (refBits I m)).1 || (I.operands (refBits I m)).2)]

theorem refBits_length (I : Interface) (m : ℕ) : (refBits I m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [refBits, ih]

/-- A correct gate label decodes to the NOR of the operands (`C` is one). -/
theorem decode_correct {b₁ b₂ : Bool} {i : Fin 3} (h : PageBank.correct b₁ b₂ i) :
    (i == 2) = !(b₁ || b₂) := by
  cases b₁ <;> cases b₂ <;> simp only [PageBank.correct] at h
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · rcases h with rfl | rfl <;> rfl

variable {Ω : Type*} [MeasurableSpace Ω] (L : Lesson) (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω)

local notation "run" => StateExperiment.supportHistory (experiment L ς hς G hG H) ω

/-- After the probe act at slot `p` and `m` gate acts at its successive releases, the router
presents the chosen record's gate `m` with the operands of the bits actually returned. -/
theorem input_gate (hω : (experiment L ς hς G hG H).own.data.toPhysicalNoiseData.Good ω)
    (B : ℝ≥0) {p m : ℕ} {τ0 : ℝ} {k : Fin 3} (c : ℕ → Fin 3)
    (hpK : p + m < L.slots) (hm : m < (L.records k).gates)
    (hprobe : (((run).native B false).search p).event = some (τ0, k))
    (hτ0 : τ0 ∈ Icc tProbe tDead)
    (hbefore : ∀ j < p, ∃ τ i, (((run).native B false).search j).event = some (τ, i) ∧ τ < tProbe)
    (hacts : ∀ i < m, (((run).native B false).search (p + 1 + i)).event =
      some (τ0 + (i + 1 : ℝ) * (1 / 5), c i))
    {r : ℝ} (hr : r ∈ Ioc (τ0 + m * (1 / 5)) (τ0 + m * (1 / 5) + 1 / 5)) (hrB : r ≤ B) :
    (run).input r = PageDelivery.gateInput (gateScale m)
      ((L.records k).operands ((List.range m).map fun i ↦ c i == 2)).1
      ((L.records k).operands ((List.range m).map fun i ↦ c i == 2)).2 := by
  let S := (run).native B false
  have hτr : τ0 < r := by have := hr.1; have : (0 : ℝ) ≤ m * (1 / 5) := by positivity
                          linarith
  have hr0 : 0 ≤ r := by linarith [hτ0.1, tProbe_eq, tBlank_mem.1, hτr]
  rw [input_from_record L ς hς G hG H ω hω B r ⟨hr0, hrB⟩]
  set h := (((run).toFinite B).coupledHistory false).val
  have hslot (j : ℕ) : h.val j = match (((run).native B false).search j).event with
      | none => emptyActionSlot (Fin 3)
      | some p => (p.1, Sum.inl p.2) := slot_of_event L ς hς G hG H ω B j
  -- the strict-past reading of each slot
  have hpast (j : ℕ) : (actionPast r h).val j =
      if (h.val j).1 < r then h.val j else emptyActionSlot (Fin 3) := rfl
  -- the last gate act's release bounds every later event
  have hlater : ∀ j, p + m < j → ∀ τ i, (S.search j).event = some (τ, i) → r ≤ τ := by
    intro j hj τ i he
    have hlast : ∃ τl il, (S.search (p + m)).event = some (τl, il) ∧ τl = τ0 + m * (1 / 5) := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; exact ⟨τ0, k, by simpa using hprobe, by simp⟩
      · have := hacts (m - 1) (by omega)
        refine ⟨τ0 + ((m - 1 : ℕ) + 1 : ℝ) * (1 / 5), c (m - 1), ?_, ?_⟩
        · have he' : p + 1 + (m - 1) = p + m := by omega
          rw [← he']; exact this
        · rw [Nat.cast_sub hpos]; push_cast; ring
    obtain ⟨τl, il, hel, hτl⟩ := hlast
    have := event_time_mono S hj hel he
    have hθ : S.positive_pause.le = S.positive_pause.le := rfl
    change τl + (1 / 5 : ℝ) ≤ τ at this
    linarith [hr.2]
  unfold mode reading
  dsimp only
  rw [probeSlot_some _ _ ⟨p, by omega⟩]
  · have hlp : ((actionPast r h).val p).2 = Sum.inl k := by
      rw [hpast, hslot p, hprobe]
      simp [hτr]
    simp only [hlp]
    have hcount : gateCount (fun j : Fin L.slots ↦ ((actionPast r h).val j.val).2) ⟨p, by omega⟩ = m := by
      apply gateCount_eq _ _ m hpK
      · intro j hpj hjm
        obtain ⟨i, hij⟩ : ∃ i, j.val = p + 1 + i := ⟨j.val - (p + 1), by
          have : p < j.val := hpj; omega⟩
        have hi : i < m := by
          have : j.val ≤ p + m := hjm; omega
        simp only [hpast, hij, hslot (p + 1 + i), hacts i hi]
        have : τ0 + (i + 1 : ℝ) * (1 / 5) < r := by
          have : ((i : ℝ) + 1) ≤ m := by exact_mod_cast hi
          linarith [hr.1]
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd this hn)]
        rfl
      · intro j hj
        simp only [hpast, hslot j.val]
        cases he : (((run).native B false).search j.val).event with
        | none => by_cases hr0 : (0 : ℝ) < r <;> simp [hr0, emptyActionSlot]
        | some q =>
          have := hlater j.val hj q.1 q.2 he
          simp [not_lt.mpr this, emptyActionSlot]
    have hbits : returnedBits (fun j : Fin L.slots ↦ ((actionPast r h).val j.val).2) ⟨p, by omega⟩ =
        (List.range m).map fun i ↦ c i == 2 := by
      unfold returnedBits
      rw [hcount]
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      have hiK : p + 1 + i < L.slots := by omega
      unfold slotBit
      rw [dite_eq_left hiK]
      simp only [hpast, hslot (p + 1 + i), hacts i hi]
      have : τ0 + (i + 1 : ℝ) * (1 / 5) < r := by
        have : ((i : ℝ) + 1) ≤ m := by exact_mod_cast hi
        linarith [hr.1]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd this hn)]
    have hlen : (returnedBits (fun j : Fin L.slots ↦ ((actionPast r h).val j.val).2)
        ⟨p, by omega⟩).length = m := by rw [hbits]; simp
    rw [dite_eq_left (by rw [hlen]; exact hm)]
    simp only [Page.menu, hbits, List.length_map, List.length_range]
  · show IsProbe _ _ ⟨p, _⟩
    simp only [IsProbe, hpast, hslot p, hprobe, hτr, ite_true, inWindow]
    simp [hτ0.1, hτ0.2]
  · intro j hj hprobej
    obtain ⟨τ, i, he, hτ⟩ := hbefore j.val hj
    simp only [IsProbe, hpast, hslot j.val, he, inWindow] at hprobej
    split_ifs at hprobej with hlt
    · simp only [decide_eq_true_eq] at hprobej
      linarith [hprobej.1.1]
    · simp [emptyActionSlot] at hprobej

/-- The gate block certificate after the probe act: on each block the twelve activity/relation
innovations stay within `.001` of their value at the block's start. -/
def GateNoise (G' : PhysicalGlobalData 3 2 Unit Unit) (τ0 : ℝ) (n : ℕ) : Prop :=
  ∀ m < n, ∀ r ∈ Icc (τ0 + m * (1 / 5)) (τ0 + m * (1 / 5) + 1 / 5),
    (∀ i, |G'.driver r.toNNReal (.inr (.inl i)) - G'.driver (τ0 + m * (1 / 5)).toNNReal (.inr (.inl i))| ≤ 1 / 1000) ∧
    ∀ i j, |G'.driver r.toNNReal (.inl (i, j)) - G'.driver (τ0 + m * (1 / 5)).toNNReal (.inl (i, j))| ≤ 1 / 1000

theorem gateInput_le (U : ℝ) (hU : 0 ≤ U) (b₁ b₂ : Bool) (i : Fin 3) :
    PageDelivery.gateInput U b₁ b₂ i ≤ 10 * U := by
  cases b₁ <;> cases b₂ <;> fin_cases i <;> simp [PageDelivery.gateInput] <;> linarith

/-- The gate induction on the lesson world: after the probe act `k` at `τ0`, entering with the
gate bank's bounds at `W₀ = 46`, on the block certificates each act `p + 1 + i` occurs at the
release `τ0 + (i+1)/5` and decodes to the reference bit `i` of the chosen record's interface (the
NOR of the operands it presents after the earlier reference bits), and the bounds re-enter at
`46(1.03)^m`. -/
theorem gates_run (hω : (experiment L ς hς G hG H).own.data.toPhysicalNoiseData.Good ω)
    (B : ℝ≥0) {p : ℕ} {τ0 : ℝ} {k : Fin 3}
    (hprobe : (((run).native B false).search p).event = some (τ0, k))
    (hτ0 : τ0 ∈ Icc tProbe tDead)
    (hbefore : ∀ j < p, ∃ τ i, (((run).native B false).search j).event = some (τ, i) ∧ τ < tProbe)
    (hpK : p + (L.records k).gates < L.slots) (hBG : τ0 + (L.records k).gates * (1 / 5) ≤ B)
    (hx0 : ∀ i, mindActivity ((run).state τ0) i ≤ 91 / 100)
    (hr0 : ∀ i, mindTrace ((run).state τ0) i () ≤ 1)
    (hW0 : ∀ i j, |mindRelation ((run).state τ0) i j| ≤ gateRelation 0)
    (hnoise : GateNoise (run) τ0 (L.records k).gates) :
    ∀ m ≤ (L.records k).gates, ∃ c : ℕ → Fin 3,
      (∀ i < m, (((run).native B false).search (p + 1 + i)).event =
        some (τ0 + (i + 1 : ℝ) * (1 / 5), c i)) ∧
      (List.range m).map (fun i ↦ c i == 2) = refBits (L.records k) m ∧
      (∀ i, mindActivity ((run).state (τ0 + m * (1 / 5))) i ≤ 91 / 100) ∧
      (∀ i, mindTrace ((run).state (τ0 + m * (1 / 5))) i () ≤ 1) ∧
      ∀ i j, |mindRelation ((run).state (τ0 + m * (1 / 5))) i j| ≤ gateRelation m := by
  have hτ0p : 0 ≤ τ0 := by
    have := hτ0.1; unfold tProbe dTeach at this; linarith
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ ↦ 0, fun i hi ↦ absurd hi (Nat.not_lt_zero _), rfl, ?_, ?_, ?_⟩ <;>
      simpa using ‹_›
  | succ m ih =>
    intro hm1
    have hm : m < (L.records k).gates := hm1
    obtain ⟨c, hacts, hbits, hx, hr, hW⟩ := ih hm.le
    set a := τ0 + m * (1 / 5) with ha_def
    have ha : 0 ≤ a := by positivity
    have hev : ∃ i₀, (((run).native B false).search (p + m)).event = some (a, i₀) := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; exact ⟨k, by simpa [ha_def] using hprobe⟩
      · refine ⟨c (m - 1), ?_⟩
        have := hacts (m - 1) (by omega)
        have he' : p + 1 + (m - 1) = p + m := by omega
        rw [he'] at this
        rw [this, ha_def, Nat.cast_sub hpos]; push_cast; ring_nf
    obtain ⟨i₀, hev⟩ := hev
    set ops := (L.records k).operands ((List.range m).map fun i ↦ c i == 2)
    have hu : ∀ r ∈ Ioc a (a + 1 / 5), (run).input r =
        PageDelivery.gateInput (100 * (1 + gateRelation m)) ops.1 ops.2 := by
      intro r hr
      have hrB : r ≤ B := by
        have : (m + 1 : ℝ) ≤ (L.records k).gates := by exact_mod_cast hm1
        linarith [hr.2]
      exact input_gate L ς hς G hG H ω hω B c (by omega) hm hprobe hτ0 hbefore
        (fun i hi ↦ hacts i hi) hr hrB
    have hξ := hnoise m hm
    have hR : 5 ≤ gateRelation m := by linarith [gateRelation_ge m]
    have hBa : a + 1 / 5 ≤ B := by
      have : (m + 1 : ℝ) ≤ (L.records k).gates := by exact_mod_cast hm1
      linarith
    obtain ⟨i, hcorr, hnext⟩ := PageBank.block_next_act noProgram ς hς G hG H (world L ς hς G) ω ha hR
      ops.1 ops.2 hx hr hW hu (fun r hr i ↦ (hξ r hr).1 i) (fun r hr i j ↦ (hξ r hr).2 i j) B hev hBa
    refine ⟨fun j ↦ if j < m then c j else i, fun j hj ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
      · simp only [hjm, ite_true]; exact hacts j hjm
      · simp only [lt_irrefl, ite_false]
        rw [show p + 1 + j = p + j + 1 by omega]
        refine hnext.trans ?_
        rw [ha_def]
        simp only [Option.some.injEq, Prod.mk.injEq, and_true]
        ring
    · rw [List.range_succ, List.map_append, refBits]
      have hl : (List.range m).map (fun j ↦ (if j < m then c j else i) == 2) =
          (List.range m).map fun j ↦ c j == 2 :=
        List.map_congr_left fun j hj ↦ by rw [List.mem_range] at hj; simp [hj]
      rw [hl, hbits]
      simp only [List.map_cons, List.map_nil, lt_irrefl, ite_false, List.append_cancel_left_eq,
        List.cons.injEq, and_true]
      rw [decode_correct hcorr, ← hbits]
    · intro j
      have h1 := PageBank.block_activity_terminal noProgram ς hς G hG H (world L ς hς G) ω ha hx
        (fun r hr i ↦ (hξ r hr).1 i) j
      have : τ0 + ((m + 1 : ℕ) : ℝ) * (1 / 5) = a + 1 / 5 := by rw [ha_def]; push_cast; ring
      rw [this]; exact (lt_trans h1 (by norm_num)).le
    · intro j
      have : τ0 + ((m + 1 : ℕ) : ℝ) * (1 / 5) = a + 1 / 5 := by rw [ha_def]; push_cast; ring
      rw [this]
      exact PageBank.block_trace noProgram ς hς G hG H (world L ς hς G) ω ha (by linarith) hx hr
        (fun r hr i ↦ (hξ r hr).1 i) j
    · intro i' j
      have : τ0 + ((m + 1 : ℕ) : ℝ) * (1 / 5) = a + 1 / 5 := by rw [ha_def]; push_cast; ring
      rw [this, gateRelation_succ]
      exact (PageBank.block_relations noProgram ς hς G hG H (world L ς hς G) ω ha (by linarith)
        (by linarith) hR hx hW (fun r hr i ↦ by
          change (run).input r i ≤ _
          rw [hu r hr]; exact gateInput_le _ (by linarith) _ _ i)
        (fun r hr i ↦ (hξ r hr).1 i) (fun r hr i j ↦ (hξ r hr).2 i j) i' j).le

end
end MindFormal.A705SupportPrograms.Page
