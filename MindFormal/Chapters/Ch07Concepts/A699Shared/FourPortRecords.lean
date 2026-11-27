import MindFormal.Chapters.Ch07Concepts.A699Shared.NativeLabels
import MindFormal.Example.A699Shared.FourPortBattery
import MindFormal.Tools.A699Shared.ConditionalLabels
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal ENNReal

def allConcepts (i : Fin 6) : Fin 10 := ⟨4+i,by omega⟩
def fineLabel (j : Fin 4) : Fin 6 := ⟨j,by omega⟩
def parentLabel (j : Fin 4) : Fin 6 := if (j : ℕ) < 2 then 4 else 5

/-- Level zero reads all six wholes, level one reads fine wholes, and
level two reads parents. The complete physical pool is unchanged. -/
def enabled (level : Fin 3) (i : Fin 6) : Prop :=
  if level = 1 then (i : ℕ) < 4 else if level = 2 then 4 ≤ (i : ℕ) else True

instance (level : Fin 3) (i : Fin 6) : Decidable (enabled level i) := by
  unfold enabled
  infer_instance

def expectedLabel (k : Fin 4) (level : Fin 3) (j : Fin 4) : Option (Fin 6) :=
  if level = 1 then (if k = 1 ∨ k = 2 then some (fineLabel j) else none)
  else if level = 2 then (if k = 1 then none else some (parentLabel j))
  else if k = 1 then some (fineLabel j) else some (parentLabel j)

/-- The complete fine/parent battery has an unambiguous protected label
in every test used by CC5. The intermediate all-label race is deliberately
left to its own native timing; the two separate levels are certified. -/
theorem expectedLabel_supported (k : Fin 4) (level : Fin 3) (j : Fin 4)
    (htest : ¬ (k = 2 ∧ level = 0)) :
    match expectedLabel k level j with
    | none => ∀ i, enabled level i → allConcepts i ∈ badLabels k j
    | some i => enabled level i ∧ allConcepts i ∈ goodLabels k j ∧
        ∀ l, l ≠ i → enabled level l → allConcepts l ∈ badLabels k j := by
  fin_cases k <;> fin_cases level <;> fin_cases j
  all_goals first
    | exact (htest ⟨rfl,rfl⟩).elim
    | norm_num [expectedLabel,enabled,fineLabel,parentLabel,goodLabels,badLabels,
        allConcepts,labels,parent,fine]
      decide

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

def levelClocks (E : StateExperiment Ω 10 1 Unit Unit J) (c : ℝ) (H : ℝ≥0)
    (α : ℝ) (level : Fin 3) (ω : Ω) (i : Fin 6) : ℝ≥0∞ :=
  if enabled level i then selectedClocks allConcepts H α (stateWindow E c H ω) i else ∞

def levelLabel (E : StateExperiment Ω 10 1 Unit Unit J) (c : ℝ) (H : ℝ≥0)
    (α : ℝ) (level : Fin 3) (ω : Ω) : Option (Fin 6) :=
  nativeFirstLabel (levelClocks E c H α level ω) H

theorem levelClocks_measurable (E : StateExperiment Ω 10 1 Unit Unit J)
    (c : ℝ) (H : ℝ≥0) (α : ℝ) (level : Fin 3) (i : Fin 6) :
    Measurable (fun ω ↦ levelClocks E c H α level ω i) := by
  unfold levelClocks
  split_ifs
  · exact (measurable_pi_apply i).comp
      ((selectedClocks_measurable allConcepts H α).comp (stateWindow_measurable E c H))
  · exact measurable_const

theorem levelLabel_measurable [MeasurableSpace (Option (Fin 6))]
    (E : StateExperiment Ω 10 1 Unit Unit J) (c : ℝ) (H : ℝ≥0) (α : ℝ) (level : Fin 3) :
    Measurable (levelLabel E c H α level) :=
  nativeFirstLabel_measurable (fun i ω ↦ levelClocks E c H α level ω i)
    (levelClocks_measurable E c H α level) H

theorem levelClocks_hit_iff (E : StateExperiment Ω 10 1 Unit Unit J)
    (c : ℝ) (H : ℝ≥0) (α : ℝ) (level : Fin 3) (ω : Ω) (i : Fin 6) :
    levelClocks E c H α level ω i ≤ H ↔
      enabled level i ∧ ω ∈ arrival E c H α (allConcepts i) := by
  unfold levelClocks
  split_ifs with hi
  · simp only [hi,true_and,selectedClocks,compactFirstHit_horizon_iff]
    rfl
  · simp [hi]

/-- The acquired battery events imply the actual exclusive label at
each native level, with absence retained. Both the pulse and read are
inside the first-arrival aperture. -/
theorem battery_event_label (E : StateExperiment Ω 10 1 Unit Unit J)
    (c : ℝ) (τ H : ℝ≥0) (α : ℝ) (k : Fin 4) (level : Fin 3) (j : Fin 4)
    (htest : ¬ (k = 2 ∧ level = 0)) :
    (poolReadSpec (goodLabels k j) (badLabels k j) τ H).event E c (τ+H) α ⊆
      {ω | levelLabel E c (τ+H) α level ω = expectedLabel k level j} := by
  intro ω hω
  have hs := expectedLabel_supported k level j htest
  cases he : expectedLabel k level j with
  | none =>
    rw [he] at hs
    apply (nativeFirstLabel_none _ _).mpr
    rintro ⟨i,hi⟩
    obtain ⟨ha,hb⟩ := (levelClocks_hit_iff E c (τ+H) α level ω i).mp hi
    exact hω.2.1 (allConcepts i) (hs i ha) hb
  | some i =>
    rw [he] at hs
    apply (nativeFirstLabel_some _ _ i).mpr
    have hi : levelClocks E c (τ+H) α level ω i ≤ (τ+H : ℝ≥0) :=
      (levelClocks_hit_iff E c (τ+H) α level ω i).mpr ⟨hs.1,hω.1 _ hs.2.1⟩
    refine ⟨hi,fun l hl ↦ Or.inl (hi.trans_lt ?_)⟩
    apply lt_of_not_ge
    intro hh
    obtain ⟨ha,hb⟩ := (levelClocks_hit_iff E c (τ+H) α level ω l).mp hh
    exact hω.2.1 (allConcepts l) (hs.2.2 l hl ha) hb

end
end MindFormal.A699Shared.FourPort
