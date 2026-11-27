import MindFormal.Example.A705SupportPrograms.SharedFormBattery
import MindFormal.Chapters.Ch10.A617PaperConsumers.FormationTables
import MindFormal.Chapters.Ch10.A705SupportPrograms.Runtime
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's verdict profiles on 02.1's shared completion: the majority tables of the three
preparations' forty-five native word histories, their profiles and the finite battery's
directed-test violations. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory Shared Logic
open scoped NNReal
open A617PaperConsumers.Formation (Word readTime letter wordVerdict listWord listWord_verdict battery_length)
open A617PaperConsumers (learningTable learningProbability learningMajority)
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Weakening's directed tests `R(w,c) ⇒ R(wa,c)`, `|w| ≤ 2`. -/
def weakChecks (R : List (Fin 2) → Fin 2 → Bool) : List Bool :=
  (binaryBattery 2).flatMap fun w ↦ ([0, 1] : List (Fin 2)).flatMap fun j ↦ ([0, 1] : List (Fin 2)).map fun i ↦
    !(R w i) || R (w ++ [j]) i

/-- Contraction's directed tests `R(wa,c) ⇔ R(waa,c)`, `|w| ≤ 1`, both directions. -/
def contractChecks (R : List (Fin 2) → Fin 2 → Bool) : List Bool :=
  (binaryBattery 1).flatMap fun w ↦ ([0, 1] : List (Fin 2)).flatMap fun j ↦ ([0, 1] : List (Fin 2)).flatMap fun i ↦
    [!(R (w ++ [j]) i) || R (w ++ [j, j]) i, !(R (w ++ [j, j]) i) || R (w ++ [j]) i]

/-- Exchange's directed tests `R(w,c) ⇒ R(w',c)` for distinct words of the same multiset. -/
def exchangeChecks (R : List (Fin 2) → Fin 2 → Bool) : List Bool :=
  (binaryBattery 3).flatMap fun w ↦
    ((binaryBattery 3).filter fun v ↦ decide (v ≠ w ∧ w.count 0 = v.count 0 ∧ w.count 1 = v.count 1)).flatMap fun v ↦
      ([0, 1] : List (Fin 2)).map fun i ↦ !(R w i) || R v i

/-- Cut's directed tests `R(w,a) ∧ R(wa,c) ⇒ R(w,c)`, `|w| ≤ 2`. -/
def cutChecks (R : List (Fin 2) → Fin 2 → Bool) : List Bool :=
  (binaryBattery 2).flatMap fun w ↦ ([0, 1] : List (Fin 2)).flatMap fun j ↦ ([0, 1] : List (Fin 2)).map fun i ↦
    !(R w j && R (w ++ [j]) i) || R w i

def ruleTests (R : List (Fin 2) → Fin 2 → Bool) : ℕ × ℕ × ℕ × ℕ :=
  ((weakChecks R).length, (contractChecks R).length, (exchangeChecks R).length, (cutChecks R).length)

def ruleViolations (R : List (Fin 2) → Fin 2 → Bool) : ℕ × ℕ × ℕ × ℕ :=
  ((weakChecks R).count false, (contractChecks R).count false, (exchangeChecks R).count false,
    (cutChecks R).count false)

set_option maxRecDepth 10000 in
theorem formation_counts :
    ruleTests (fun w i ↦ w.getLast? == some i) = (28, 24, 28, 28) ∧
    ruleViolations (fun w i ↦ w.getLast? == some i) = (6, 0, 10, 0) ∧
    ruleTests (fun w _ ↦ !w.isEmpty) = (28, 24, 28, 28) ∧
    ruleViolations (fun w _ ↦ !w.isEmpty) = (0, 0, 0, 0) := by
  decide +kernel

theorem flatMap_congr' {α β : Type*} (l : List α) {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self, ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))]

/-- The directed tests read their relation only on the battery's words. -/
theorem checks_congr {R R' : List (Fin 2) → Fin 2 → Bool}
    (h : ∀ w ∈ binaryBattery 3, ∀ i, R w i = R' w i) :
    weakChecks R = weakChecks R' ∧ contractChecks R = contractChecks R' ∧
      exchangeChecks R = exchangeChecks R' ∧ cutChecks R = cutChecks R' := by
  obtain ⟨h1, h1', h2, h3, -⟩ := battery_facts
  refine ⟨flatMap_congr' _ fun w hw ↦ ?_, flatMap_congr' _ fun w hw ↦ ?_, flatMap_congr' _ fun w hw ↦ ?_,
    flatMap_congr' _ fun w hw ↦ ?_⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      h w (h3 w hw), h (w ++ [0]) (h1 w hw 0), h (w ++ [1]) (h1 w hw 1)]
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h (w ++ [0]) (h1' w hw 0),
      h (w ++ [1]) (h1' w hw 1), h (w ++ [0, 0]) (h2 w hw 0), h (w ++ [1, 1]) (h2 w hw 1)]
  · apply flatMap_congr' _ fun v hv ↦ ?_
    have hv3 := (List.mem_filter.mp hv).1
    simp only [List.map_cons, List.map_nil, h w hw, h v hv3]
  · simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      h w (h3 w hw), h (w ++ [0]) (h1 w hw 0), h (w ++ [1]) (h1 w hw 1)]

theorem rule_counts_congr {R R' : List (Fin 2) → Fin 2 → Bool}
    (h : ∀ w ∈ binaryBattery 3, ∀ i, R w i = R' w i) :
    ruleTests R = ruleTests R' ∧ ruleViolations R = ruleViolations R' := by
  obtain ⟨e1, e2, e3, e4⟩ := checks_congr h
  unfold ruleTests ruleViolations
  rw [e1, e2, e3, e4]
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 10000 in
theorem battery_card : ((Finset.univ : Finset (Fin 3)) ×ˢ (binaryBattery 3).toFinset).card = 45 := by
  decide +kernel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 06.14, clause 2: majority and finite-battery rule-profile reversal `0101 → 1111 → 0101` with
the stated clearance. For any completed original Brownian ground `B`, take the forty-five native
word histories of 02.1's shared completion (constant gain `.01`, all fifty-four original
innovations): the naive, retained and rehearsed preparations, each followed by one fixed word of
length at most three from the same interface, read at the word's last aperture (the empty word at
`T₀`) as membership of `A`, `B` in the aware set (activity at least `.05`). Each history's marginal
probability of a true table cell exceeds `1 - 3.493·10⁻¹⁴` and of a false one is below
`3.493·10⁻¹⁴`, so every majority bit clears `1/2` by more than `1/2 - 3.493·10⁻¹⁴` and equals the
table: last letter of a nonempty word for the naive and rehearsed preparations, both letters for
the retained one. The weakening/contraction/exchange/cut majority profiles are `0101, 1111, 0101`;
on the `28, 24, 28, 28` directed tests the violations are `(6, 0, 10, 0)`, `(0, 0, 0, 0)`,
`(6, 0, 10, 0)`; and one event of failure below `45 · 3.493·10⁻¹⁴` carries all forty-five tables
jointly, by a union bound without any independence. Supplied steps: none. -/
@[clause "06.14" 2]
theorem result_06_14_2_L706 (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    let E : Fin 3 → List (Fin 2) → StateExperiment Ω 6 2 Unit Unit Coord :=
      fun stage l ↦ formationExperiment B hB stage (listWord l)
    let H : Fin 3 → List (Fin 2) → ℝ := fun _ l ↦ readTime (listWord l)
    (∀ stage, ∀ l ∈ binaryBattery 3, ∀ i,
      (learningTable stage l i = true → 1 - 3493 / 10 ^ 17 < learningProbability E H (1 / 20) letter stage l i) ∧
      (learningTable stage l i = false → learningProbability E H (1 / 20) letter stage l i < 3493 / 10 ^ 17) ∧
      1 / 2 - 3493 / 10 ^ 17 < |learningProbability E H (1 / 20) letter stage l i - 1 / 2| ∧
      learningMajority E H (1 / 20) letter stage l i = learningTable stage l i) ∧
    binaryProfile (learningMajority E H (1 / 20) letter 0) = 5 ∧
    binaryProfile (learningMajority E H (1 / 20) letter 1) = 15 ∧
    binaryProfile (learningMajority E H (1 / 20) letter 2) = 5 ∧
    ruleTests (learningMajority E H (1 / 20) letter 0) = (28, 24, 28, 28) ∧
    ruleViolations (learningMajority E H (1 / 20) letter 0) = (6, 0, 10, 0) ∧
    ruleViolations (learningMajority E H (1 / 20) letter 1) = (0, 0, 0, 0) ∧
    ruleViolations (learningMajority E H (1 / 20) letter 2) = (6, 0, 10, 0) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ B.μ.real goodᶜ < 45 * (3493 / 10 ^ 17) ∧
      ∀ ω ∈ good, ∀ stage, ∀ l ∈ binaryBattery 3, ∀ i,
        (1 / 20 ≤ ((E stage l).supportHistory ω).x (H stage l) (letter i) ↔ learningTable stage l i = true) := by
  intro E H
  have := B.probability
  -- one event per history
  have hev (stage : Fin 3) (l : List (Fin 2)) := history_event B hB stage (listWord l)
  choose good hm hp hg using hev
  have hread (stage : Fin 3) (l : List (Fin 2)) (hl : l ∈ binaryBattery 3) (ω : Ω) (hω : ω ∈ good stage l) (i : Fin 2) :
      (1 / 20 ≤ ((E stage l).supportHistory ω).x (H stage l) (letter i) ↔ learningTable stage l i = true) := by
    rw [← listWord_verdict stage l (battery_length l hl) i]
    exact hg stage l ω hω i
  -- the marginals
  have hmarg (stage : Fin 3) (l : List (Fin 2)) (hl : l ∈ binaryBattery 3) (i : Fin 2) :
      (learningTable stage l i = true → 1 - 3493 / 10 ^ 17 < learningProbability E H (1 / 20) letter stage l i) ∧
      (learningTable stage l i = false → learningProbability E H (1 / 20) letter stage l i < 3493 / 10 ^ 17) ∧
      1 / 2 - 3493 / 10 ^ 17 < |learningProbability E H (1 / 20) letter stage l i - 1 / 2| ∧
      learningMajority E H (1 / 20) letter stage l i = learningTable stage l i := by
    have hc := probReal_add_probReal_compl (μ := B.μ) (hm stage l)
    have hP : learningProbability E H (1 / 20) letter stage l i =
        B.μ.real {ω | 1 / 20 ≤ ((E stage l).supportHistory ω).x (H stage l) (letter i)} := rfl
    have hgood := hp stage l
    unfold learningMajority
    rw [hP]
    cases hb : learningTable stage l i
    · have hs : {ω | 1 / 20 ≤ ((E stage l).supportHistory ω).x (H stage l) (letter i)} ⊆ (good stage l)ᶜ := by
        intro ω hω hgω
        have := (hread stage l hl ω hgω i).mp hω
        rw [hb] at this; cases this
      have hm' := measureReal_mono (μ := B.μ) hs (measure_ne_top B.μ _)
      have hnn : 0 ≤ B.μ.real {ω | 1 / 20 ≤ ((E stage l).supportHistory ω).x (H stage l) (letter i)} :=
        measureReal_nonneg
      refine ⟨by simp, fun _ ↦ by linarith, ?_, decide_eq_false (by linarith)⟩
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · have hs : good stage l ⊆ {ω | 1 / 20 ≤ ((E stage l).supportHistory ω).x (H stage l) (letter i)} :=
        fun ω hω ↦ (hread stage l hl ω hω i).mpr hb
      have hm' := measureReal_mono (μ := B.μ) hs (measure_ne_top B.μ _)
      refine ⟨fun _ ↦ by linarith, by simp, ?_, decide_eq_true (by linarith)⟩
      rw [abs_of_pos (by linarith)]; linarith
  have hmaj (stage : Fin 3) : ∀ w ∈ binaryBattery 3, ∀ i,
      learningMajority E H (1 / 20) letter stage w i = learningTable stage w i :=
    fun w hw i ↦ (hmarg stage w hw i).2.2.2
  have hlt0 : learningTable 0 = fun w i ↦ w.getLast? == some i := by
    funext w i; simp [learningTable]
  have hlt1 : learningTable 1 = fun w _ ↦ !w.isEmpty := by
    funext w i; simp [learningTable]
  have hlt2 : learningTable 2 = fun w i ↦ w.getLast? == some i := by
    funext w i; simp [learningTable]
  obtain ⟨c1, c2, c3, c4⟩ := formation_counts
  refine ⟨hmarg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [binaryProfile_congr (hmaj 0), hlt0]; exact formation_tables.1
  · rw [binaryProfile_congr (hmaj 1), hlt1]; exact formation_tables.2
  · rw [binaryProfile_congr (hmaj 2), hlt2]; exact formation_tables.1
  · rw [(rule_counts_congr (hmaj 0)).1, hlt0]; exact c1
  · rw [(rule_counts_congr (hmaj 0)).2, hlt0]; exact c2
  · rw [(rule_counts_congr (hmaj 1)).2, hlt1]; exact c4
  · rw [(rule_counts_congr (hmaj 2)).2, hlt2]; exact c2
  · -- the joint event over the forty-five histories
    let S := (Finset.univ : Finset (Fin 3)) ×ˢ (binaryBattery 3).toFinset
    refine ⟨⋂ p ∈ S, good p.1 p.2, ?_, ?_, ?_⟩
    · exact Finset.measurableSet_biInter S (fun p _ ↦ hm p.1 p.2)
    · rw [compl_iInter₂]
      refine (measureReal_biUnion_finset_le S _).trans_lt ?_
      calc ∑ p ∈ S, B.μ.real (good p.1 p.2)ᶜ < ∑ _p ∈ S, (3493 / 10 ^ 17 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty ⟨(0, []), Finset.mem_product.mpr ⟨Finset.mem_univ _,
              List.mem_toFinset.mpr (by decide)⟩⟩ (fun p _ ↦ hp p.1 p.2)
        _ = 45 * (3493 / 10 ^ 17) := by rw [Finset.sum_const, battery_card, nsmul_eq_mul]; norm_num
    · intro ω hω stage l hl i
      have hω' := mem_iInter₂.mp hω (stage, l) (Finset.mem_product.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mpr hl⟩)
      exact hread stage l hl ω hω' i

end
end MindFormal.A705SupportPrograms
