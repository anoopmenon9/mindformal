import MindFormal.Example.A617PaperConsumers.FormationRun
import MindFormal.Run.GroupReplayClocks

set_option linter.style.header false

/-! The literal three-preparation, fifteen-word calendar; no rule verdict is input. -/
namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Word := (k : Fin 4) × (Fin k.val → Fin 2)

def ready : ℝ := 14010
def horizon : ℝ≥0 := 140183 / 10
def letter (i : Fin 2) : Fin 6 := ⟨i.val, by omega⟩
def aperture (j : ℕ) : ℝ := ready + 4 * j
def readTime (w : Word) : ℝ :=
  if w.1.val = 0 then ready else aperture (w.1.val - 1) + 3 / 10

def preparation (stage : Fin 3) (t : ℝ) (i : Fin 6) : ℝ :=
  if i.val < 2 then
    if stage ≠ 0 ∧ t ∈ Icc (0 : ℝ) 4000 then 100
    else if stage = 2 ∧ t ∈ Icc (5000 : ℝ) 14000 then 1 / 2 else 0
  else 0

def presented (w : Word) (t : ℝ) (i : Fin 6) : Prop :=
  ∃ j : Fin w.1.val, i = letter (w.2 j) ∧ t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10)

def wordInput (w : Word) (t : ℝ) (i : Fin 6) : ℝ := if presented w t i then 1 / 2 else 0

def CReturn (t : ℝ) (h : FiniteActionHistory (Fin 6)) : Prop :=
  ∃ k, (∃ i, (h.val k).2 = Sum.inl i) ∧ (h.val k).1 ∈ Ioo (t - 1 / 20) t

def received (ε td : ℝ) (stage : Fin 3) (w : Word)
    (p : ℝ × FiniteActionHistory (Fin 6)) (i : Fin 6) : ℝ :=
  (if p.1 < ready then preparation stage p.1 i else wordInput w p.1 i) +
    (if i = port 0 ∨ i = port 1 then if p.1 ≤ td then ε else 2 * ε else 0) +
    (if i = 2 ∧ CReturn p.1 p.2 then ε else 0)

theorem word_count : Fintype.card Word = 15 := by
  norm_num [Word, Fintype.card_sigma, Fin.sum_univ_succ]

theorem history_count : Fintype.card (Fin 3 × Word) = 45 := by
  rw [Fintype.card_prod, Fintype.card_fin, word_count]

theorem read_time_bounds (w : Word) : ready ≤ readTime w ∧ readTime w ≤ horizon := by
  have hk := w.1.isLt
  dsimp [readTime, aperture, ready, horizon]
  split_ifs with hz
  · norm_num
  · have hnat : w.1.val - 1 ≤ 2 := by omega
    have hcast : ((w.1.val - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hnat
    have hnonneg : (0 : ℝ) ≤ (w.1.val - 1 : ℕ) := Nat.cast_nonneg _
    constructor <;> linarith

theorem preparation_bounds (stage : Fin 3) (t : ℝ) (i : Fin 6) :
    0 ≤ preparation stage t i ∧ preparation stage t i ≤ 100 := by
  unfold preparation
  split_ifs <;> norm_num

theorem word_input_bounds (w : Word) (t : ℝ) (i : Fin 6) :
    0 ≤ wordInput w t i ∧ wordInput w t i ≤ 1 / 2 := by
  unfold wordInput
  split_ifs <;> norm_num

theorem received_bounds {ε : ℝ} (hε : 0 ≤ ε) (td : ℝ) (stage : Fin 3) (w : Word)
    (p : ℝ × FiniteActionHistory (Fin 6)) (i : Fin 6) :
    0 ≤ received ε td stage w p i ∧ received ε td stage w p i ≤ 100 + 3 * ε := by
  have hp := preparation_bounds stage p.1 i
  have hw := word_input_bounds w p.1 i
  unfold received
  split_ifs <;> constructor <;> linarith

theorem received_off_sensed (ε td : ℝ) (stage : Fin 3) (w : Word)
    (p : ℝ × FiniteActionHistory (Fin 6)) (i : Fin 6) (hi : i ∉ base.sensed) :
    received ε td stage w p i = 0 := by
  have hi5 : i = 5 := by
    fin_cases i <;> simp_all [base]
  subst i
  have hn : ¬ presented w p.1 5 := by
    rintro ⟨j, hj, _⟩
    have he := congrArg Fin.val hj
    dsimp [letter] at he
    have := (w.2 j).isLt
    omega
  simp [received, preparation, wordInput, hn, port]

theorem received_measurable (ε td : ℝ) (stage : Fin 3) (w : Word) :
    Measurable (received ε td stage w) := by
  apply Measurable.of_eval
  intro i
  have hp : Measurable (fun t : ℝ ↦ preparation stage t i) := by
    unfold preparation
    exact Measurable.ite (by measurability)
      (Measurable.ite (by measurability) measurable_const
        (Measurable.ite (by measurability) measurable_const measurable_const)) measurable_const
  have hw : MeasurableSet {t : ℝ | presented w t i} := by
    unfold presented
    simp only [ofPred_exists]
    apply MeasurableSet.iUnion
    intro j
    by_cases hi : i = letter (w.2 j)
    · simpa only [hi, true_and, Set.ofPred_mem_eq] using
        (measurableSet_Icc : MeasurableSet (Icc (aperture j.val) (aperture j.val + 3 / 10)))
    · simpa only [hi, false_and, Set.ofPred_false] using
        (MeasurableSet.empty : MeasurableSet (∅ : Set ℝ))
  have hc : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 6) | CReturn p.1 p.2} := by
    unfold CReturn
    simp only [ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    have hm : Measurable fun h : FiniteActionHistory (Fin 6) ↦ h.val k :=
      (measurable_pi_apply k).comp measurable_subtype_coe
    have he : Measurable fun p : ℝ × FiniteActionHistory (Fin 6) ↦ (p.2.val k).1 :=
      hm.fst.comp measurable_snd
    have hl : Measurable fun p : ℝ × FiniteActionHistory (Fin 6) ↦ (p.2.val k).2 :=
      hm.snd.comp measurable_snd
    apply MeasurableSet.inter
    · change MeasurableSet {p : ℝ × FiniteActionHistory (Fin 6) |
        ∃ i : Fin 6, (p.2.val k).2 = Sum.inl i}
      have hU := MeasurableSet.iUnion (fun i : Fin 6 ↦
        (measurableSet_singleton (Sum.inl i)).preimage hl)
      have hset : {p : ℝ × FiniteActionHistory (Fin 6) |
          ∃ i : Fin 6, (p.2.val k).2 = Sum.inl i} =
          ⋃ i : Fin 6, (fun p : ℝ × FiniteActionHistory (Fin 6) ↦
            (p.2.val k).2) ⁻¹' {Sum.inl i} := by
        ext p
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_ofPred_eq]
      rw [hset]
      exact hU
    · exact (measurableSet_lt (measurable_fst.sub_const (1 / 20)) he).inter
        (measurableSet_lt he measurable_fst)
  have hprim : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 6) |
      i = port 0 ∨ i = port 1} := by
    by_cases hi : i = port 0 ∨ i = port 1 <;> simp [hi]
  have hC : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 6) | i = 2} := by
    by_cases hi : i = 2 <;> simp [hi]
  unfold received
  exact (((hp.comp measurable_fst).ite (measurableSet_lt measurable_fst measurable_const)
    ((Measurable.ite hw measurable_const measurable_const).comp measurable_fst)).add
    (Measurable.ite hprim
      (Measurable.ite (measurableSet_le measurable_fst measurable_const)
        measurable_const measurable_const) measurable_const)).add
    (Measurable.ite (hC.inter hc)
      measurable_const measurable_const)

end
end MindFormal.A617PaperConsumers.Formation
