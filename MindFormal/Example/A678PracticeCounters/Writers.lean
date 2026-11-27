import MindFormal.Example.A678PracticeCounters.Activity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {k : Fin 3} {r : Native k hB} {L : r.Regulator} {ω : Ω}

namespace Certified
variable (Q : Certified L ω)

theorem banks {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) :
    (∀ i j, |mindRelation (Q.realization.path.state t) i j| ≤ t / 10000 + allowance) ∧
    (∀ i, |mindValue (Q.realization.path.state t) i 0 () - (initialValue k i : ℝ)| ≤
      (valueRate k : ℝ) * t + allowance) := by
  constructor
  · intro i j
    have h := Q.realization.path.coord_bound (.inl (i,j)) rfl ht.1 (K := 1 / 10000)
      (fun s hs ↦ by
        rw [Q.data_eq]
        have he := drift_bound (.inl (i,j)) _ ((checked k).1 i j)
          (Q.box s ⟨hs.1.le,hs.2.le.trans ht.2⟩) _ _
          (Q.input_bounds s) (Q.realization.path.pulse_mem s)
        norm_num at he
        exact he)
    rw [Q.initial] at h
    norm_num [start,data] at h
    change |mindRelation (Q.realization.path.state t) i j| ≤ _ at h
    change |mindRelation (Q.realization.path.state t) i j| ≤ _
    have hn := Q.innovation (.inl (i,j)) t.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    nlinarith
  · intro i
    have h := Q.realization.path.coord_bound (.inr (.inr (.inl (i,0,())))) rfl ht.1
      (K := valueRate k) (fun s hs ↦ by
        rw [Q.data_eq]
        exact drift_bound (.inr (.inr (.inl (i,0,())))) _ ((checked k).2 i)
          (Q.box s ⟨hs.1.le,hs.2.le.trans ht.2⟩) _ _
          (Q.input_bounds s) (Q.realization.path.pulse_mem s))
    rw [Q.initial] at h
    change |mindValue (Q.realization.path.state t) i 0 () - (initialValue k i : ℝ)| ≤ _ at h
    exact h.trans (add_le_add le_rfl (Q.innovation _ _
      (Real.toNNReal_le_iff_le_coe.mpr ht.2)))

theorem local_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) :
    RExpr.InBox (localBox k)
      (Sum.elim (Q.realization.path.state t)
        (Sum.elim (Q.realization.path.input t) (Q.realization.path.pulse t))) := by
  intro c
  rcases c with (ij | (i | (iba | il))) | (i | i)
  · obtain ⟨i,j⟩ := ij
    have h := (Q.banks ht).1 i j
    norm_num [localBox,allowance] at h ⊢
    change -(3 / 10000 : ℝ) ≤ mindRelation (Q.realization.path.state t) i j ∧
      mindRelation (Q.realization.path.state t) i j ≤ 3 / 10000
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,ht.2]
  · simpa [localBox,mindActivity] using Q.activity ht i
  · obtain ⟨i,b,a⟩ := iba
    fin_cases b
    cases a
    have h := (Q.banks ht).2 i
    fin_cases k <;> fin_cases i <;>
      norm_num [localBox,initialValue,valueRate,allowance,mindValue] at h ⊢ <;>
      constructor <;> nlinarith [(abs_le.mp h).1,(abs_le.mp h).2,ht.2]
  · obtain ⟨i,l⟩ := il
    cases l
    simpa [localBox,mindTrace] using Q.trace ht i
  · simpa [localBox,coefficientBox] using Q.input_bounds t i
  · rcases (show Q.realization.path.pulse t i = 0 ∨ Q.realization.path.pulse t i = 1 by
      simpa using Q.realization.path.pulse_mem t i) with h | h <;>
      simp [localBox,coefficientBox,h]

theorem writer_field {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) (i j : Fin 2) :
    (writerLow k i j : ℝ) ≤
      assembledDrift Q.realization.path.data (Q.realization.path.input t)
        (Q.realization.path.pulse t) (Q.realization.path.state t) (.inl (i,j)) ∧
    assembledDrift Q.realization.path.data (Q.realization.path.input t)
      (Q.realization.path.pulse t) (Q.realization.path.state t) (.inl (i,j)) ≤
        (writerHigh k i j : ℝ) := by
  have hc := (local_checked k).1 i j
  have he := (RExpr.bound_sound (localBox k) ((data k).driftE (.inl (i,j))) hc.1).1 _
    (Q.local_mem ht)
  have hd := (data k).drift_eval (admissible k) (Q.realization.path.input t)
    (Q.realization.path.pulse t) (Q.realization.path.state t)
    (Q.realization.path.physical t).2 (.inl (i,j))
  change assembledDrift (mind k).drift _ _ _ _ = _ at hd
  rw [← hd] at he
  rw [Q.data_eq]
  exact ⟨(Rat.cast_le.mpr hc.2.1).trans he.1,he.2.trans (Rat.cast_le.mpr hc.2.2)⟩

theorem relation_interval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) (i j : Fin 2) :
    (writerLow k i j : ℝ) * t - allowance ≤ mindRelation (Q.realization.path.state t) i j ∧
      mindRelation (Q.realization.path.state t) i j ≤
        (writerHigh k i j : ℝ) * t + allowance := by
  have he := coordinate_interval Q.realization.path (.inl (i,j)) rfl le_rfl ht.1
    (b := allowance) (by
      simp only [Real.toNNReal_zero,Q.realization.path.driver_zero,Pi.zero_apply,sub_zero]
      exact Q.innovation _ _ (Real.toNNReal_le_iff_le_coe.mpr ht.2))
    (fun s hs ↦ Q.writer_field ⟨hs.1,hs.2.trans ht.2⟩ i j)
  rw [Q.initial] at he
  simpa [start,data,mindRelation] using he

theorem useful_acquisition :
    0 < mindRelation (Q.realization.path.state (1 / 2)) 0 1 ∧
    mindRelation (Q.realization.path.state (1 / 2)) 0 1 <
      mindRelation (Q.realization.path.state (3 / 2)) 0 1 := by
  have h0 := Q.relation_interval (t := 1 / 2) (by norm_num) 0 1
  have hn : |Q.realization.path.driver (3 / 2 : ℝ).toNNReal (.inl (0,1)) -
      Q.realization.path.driver (1 / 2 : ℝ).toNNReal (.inl (0,1))| ≤ 2 * allowance := by
    have ha := Q.innovation (.inl (0,1)) (3 / 2 : ℝ).toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr (by norm_num))
    have hb := Q.innovation (.inl (0,1)) (1 / 2 : ℝ).toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr (by norm_num))
    exact (abs_sub _ _).trans (by linarith)
  have h1 := coordinate_interval Q.realization.path (.inl (0,1)) rfl
    (a := 1 / 2) (t := 3 / 2) (by norm_num) (by norm_num)
    (b := 2 * allowance) hn
    (fun s hs ↦ Q.writer_field (by constructor <;> linarith [hs.1,hs.2]) 0 1)
  change _ ≤ mindRelation (Q.realization.path.state (3 / 2)) 0 1 -
      mindRelation (Q.realization.path.state (1 / 2)) 0 1 ∧ _ at h1
  fin_cases k <;> norm_num [writerLow,gainSize,allowance] at h0 h1 ⊢ <;>
    constructor <;> linarith [h0.1,h1.1]

theorem adverse_value_field (hk : k = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) :
    9 / 10 ≤ assembledDrift Q.realization.path.data (Q.realization.path.input t)
      (Q.realization.path.pulse t) (Q.realization.path.state t)
      (.inr (.inr (.inl (0,0,())))) ∧
    assembledDrift Q.realization.path.data (Q.realization.path.input t)
      (Q.realization.path.pulse t) (Q.realization.path.state t)
      (.inr (.inr (.inl (0,0,())))) ≤ 11 / 10 := by
  subst k
  have hc := (local_checked 0).2 rfl
  have he := (RExpr.bound_sound (localBox 0)
    ((data 0).driftE (.inr (.inr (.inl (0,0,()))))) hc.1).1 _ (Q.local_mem ht)
  have hd := (data 0).drift_eval (admissible 0) (Q.realization.path.input t)
    (Q.realization.path.pulse t) (Q.realization.path.state t)
    (Q.realization.path.physical t).2 (.inr (.inr (.inl (0,0,()))))
  change assembledDrift (mind 0).drift _ _ _ _ = _ at hd
  rw [← hd] at he
  have hl : ((9 / 10 : ℚ) : ℝ) ≤
      ((RExpr.bound (localBox 0) ((data 0).driftE (.inr (.inr (.inl (0,0,())))))).lo : ℝ) :=
    Rat.cast_le.mpr hc.2.1
  have hu : ((RExpr.bound (localBox 0)
      ((data 0).driftE (.inr (.inr (.inl (0,0,())))))).hi : ℝ) ≤ ((11 / 10 : ℚ) : ℝ) :=
    Rat.cast_le.mpr hc.2.2
  rw [Q.data_eq]
  norm_num at hl hu
  exact ⟨hl.trans he.1,he.2.trans hu⟩

theorem adverse_value (hk : k = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) :
    9 / 10 * t - allowance ≤ mindValue (Q.realization.path.state t) 0 0 () ∧
      mindValue (Q.realization.path.state t) 0 0 () ≤ 11 / 10 * t + allowance := by
  have he := coordinate_interval Q.realization.path (.inr (.inr (.inl (0,0,())))) rfl
    le_rfl ht.1 (b := allowance) (by
      simp only [Real.toNNReal_zero,Q.realization.path.driver_zero,Pi.zero_apply,sub_zero]
      exact Q.innovation _ _ (Real.toNNReal_le_iff_le_coe.mpr ht.2))
    (fun s hs ↦ Q.adverse_value_field hk ⟨hs.1,hs.2.trans ht.2⟩)
  rw [Q.initial] at he
  simpa [start,data,mindValue,initialValue] using he

end Certified
end
end MindFormal.A678PracticeCounters
