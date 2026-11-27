import MindFormal.Example.A595Carried.RecallBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false

namespace MindFormal.A595Carried.Recall
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def baseline (high : Bool) (z : MindState (Fin 3) 2 Unit Unit) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ u i+∑ j,mindRelation (initial high) i j*mindActivity z j

theorem baseline_nonneg (high : Bool) (z : MindState (Fin 3) 2 Unit Unit)
    (u : Fin 3 → ℝ) (hz : PhysicalMindState z) (hu : 0 ≤ u) : 0 ≤ baseline high z u := by
  intro i
  apply add_nonneg (hu i) (Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hz.1 j))
  cases high <;> fin_cases i <;> fin_cases j <;> norm_num [initial,mindRelation]

theorem baseline_true (z : MindState (Fin 3) 2 Unit Unit) (u : Fin 3 → ℝ) :
    baseline true z u = ![u 0,u 1+4*mindActivity z 0,u 2] := by
  ext i
  fin_cases i <;> simp [baseline,initial,mindRelation,Fin.sum_univ_succ]

theorem baseline_false (z : MindState (Fin 3) 2 Unit Unit) (u : Fin 3 → ℝ) :
    baseline false z u=u := by
  ext i
  simp [baseline,initial,mindRelation]

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 3))
  (hB : CompletedEquationGround B) (high : Bool) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experiment B hB high) ω

theorem window_target_error (hn : WindowNoise B hB high ω)
    (hu : ∀ t ∈ Icc (0 : ℝ) horizon,∀ i,(G).input t i ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) horizon,∀ i,
      |(G).target i t-normalizedTarget 1 (1/10)
        (baseline high ((G).state t) ((G).input t)) i| ≤ 1/100000 := by
  have hx := window_caps B hB high ω hn
  have hw := window_rows B hB high ω hn hu
  intro t ht i
  have he (j) := entered_pool_error parameters ((G).state t) (initial high)
    ((G).input t) ((G).pulse t) (by norm_num [rowAllowance]) ((G).realPath t).property
    (fun k ↦ (hx t ht k).1.2) (fun k ↦ (hx t ht k).2.2) (hw t ht)
    ((G).input_nonneg t) ((G).pulse_mem t)
    (by intro k l; cases high <;> fin_cases k <;> fin_cases l <;> norm_num [initial,mindRelation]) j
  have h := normalizedTarget_lipschitz (g := (1/10 : ℝ)) (by norm_num : (0 : ℝ) < 1)
    (assembledInputs (canonicalPresenceData (mind parameters).drift)
      ((G).input t) ((G).pulse t) ((G).state t))
    (baseline high ((G).state t) ((G).input t)) (fun j ↦ le_max_right _ _)
    (baseline_nonneg _ _ _ ((G).realPath t).property ((G).input_nonneg t)) i
  change |(G).target i t-normalizedTarget 1 (1/10)
    (baseline high ((G).state t) ((G).input t)) i| ≤
    (1/(1 : ℝ))*∑ j,|assembledInputs _ _ _ _ j-baseline high ((G).state t) ((G).input t) j| at h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ he j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  apply h.trans
  norm_num only [one_div_one,one_mul]
  exact hs.trans (by norm_num [parameters,rowAllowance])

theorem strong_target (hn : WindowNoise B hB true ω)
    (hu : ∀ t ∈ Icc (0 : ℝ) horizon,
      (∀ i,((experiment B hB true).supportHistory ω).input t i ≤ 1) ∧
        ((experiment B hB true).supportHistory ω).input t 0=1 ∧
        ((experiment B hB true).supportHistory ω).input t 1=0) :
    ∀ t ∈ Icc (0 : ℝ) horizon,
      1/10 ≤ ((experiment B hB true).supportHistory ω).target 1 t := by
  let D := (experiment B hB true).supportHistory ω
  have he := window_target_error B hB true ω hn (fun t ht ↦ (hu t ht).1)
  have hx := window_activity_change B hB true ω hn
  intro t ht
  have ha := (abs_le.mp (hx t ht 0)).1
  norm_num [initial,mindActivity,horizon,allowance] at ha
  change (1/4 : ℝ) ≤ mindActivity (D.state t) 0+5001/500000000 at ha
  have hz := (D.realPath t).property.1 0
  change 0 ≤ mindActivity (D.state t) 0 at hz
  have hu2 := (hu t ht).1 2
  change D.input t 2 ≤ 1 at hu2
  have hu2n : 0 ≤ D.input t 2 := D.input_nonneg t 2
  have hden : 0 < 2+4*mindActivity (D.state t) 0+D.input t 2 := by
    linarith
  have hb : (14/100 : ℝ) ≤ normalizedTarget 1 (1/10)
      (baseline true (D.state t) (D.input t)) 1 := by
    rw [baseline_true]
    norm_num [normalizedTarget,pool,Fin.sum_univ_succ]
    rw [(hu t ht).2.1,(hu t ht).2.2]
    have hh : (24/100 : ℝ) ≤ 4*mindActivity (D.state t) 0/
        (2+4*mindActivity (D.state t) 0+D.input t 2) := by
      rw [le_div_iff₀ hden]
      linarith
    convert (show (14/100 : ℝ) ≤ 4*mindActivity (D.state t) 0/
        (2+4*mindActivity (D.state t) 0+D.input t 2)-1/10 by linarith) using 1 <;> ring
  have hh := (abs_le.mp (he t ht 1)).1
  linarith

theorem weak_target (hn : WindowNoise B hB false ω)
    (hu : ∀ t ∈ Icc (0 : ℝ) horizon,
      (∀ i,((experiment B hB false).supportHistory ω).input t i ≤ 1) ∧
        ((experiment B hB false).supportHistory ω).input t 0=1 ∧
        ((experiment B hB false).supportHistory ω).input t 1=0) :
    ∀ t ∈ Icc (0 : ℝ) horizon,
      ((experiment B hB false).supportHistory ω).target 1 t ≤ 1/100000 := by
  have he := window_target_error B hB false ω hn (fun t ht ↦ (hu t ht).1)
  intro t ht
  have hh := (abs_le.mp (he t ht 1)).2
  rw [baseline_false] at hh
  have hz : normalizedTarget 1 (1/10)
      (((experiment B hB false).supportHistory ω).input t) 1=0 := by
    simp [normalizedTarget,(hu t ht).2.2]
  rw [hz,sub_zero] at hh
  exact hh

end
end MindFormal.A595Carried.Recall
