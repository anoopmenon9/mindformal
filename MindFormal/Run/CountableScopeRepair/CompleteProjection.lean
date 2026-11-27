import MindFormal.Run.CountableScopeRepair.LocalRows
import MindFormal.Run.GroupsWorld.CompleteNative
import MindFormal.Tools.GroupsWorld.RowHorizon
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair.CompleteProjection
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def writer (a : A) (t : ℝ≥0) (ω : Ω) :=
  assembledDrift (E.observed.member a).drift (E.observed.input t ω a)
    (E.observed.rawMode t ω a) (E.observed.path a t ω)

def coordinateInnovation (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  E.observed.path a t ω c - E.observed.path a 0 ω c -
    (∫ s in Ioc 0 t, writer E a s ω c ∂timeMeasure) - E.observed.push a t ω c

def innovation (a : A) (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := ∑ c, b c * coordinateInnovation E a c t ω

def loading (a : A) (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (z : ℝ≥0 × Ω) (j : J) : ℝ :=
  ∑ c, b c * (E.observed.member a).amplitude
    (E.observed.path a z.1 z.2, E.observed.input z.1 z.2 a,
      E.observed.rawMode z.1 z.2 a) c j

omit [Countable J] in
/-- The stochastic remainder is computed from the literal complete native
state, full writer and signed normal push, including II/III boundaries. -/
theorem window_innovation (k : ℕ) : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ k → ∀ c,
    coordinateInnovation E a c (min t ((E.equations.window k).time ω)) ω =
      rowCont hB k ((E.equations.window k).rows a c) t ω := by
  let w := E.equations.window k
  have hi (a : A) := ae_integrableOn_section ((w.drift_square a).integrable one_le_two)
  filter_upwards [w.equation, w.drift_native, ae_all_iff.mpr hi] with ω he hn hi a t ht c
  have hd : driftPath (w.drift a) k t ω c =
      ∫ s in Ioc 0 (min t (w.time ω)), writer E a s ω c ∂timeMeasure := by
    rw [driftPath, min_eq_left ht]
    have hm : (∫ s in Ioc 0 t, w.drift a (s, ω) ∂timeMeasure) c =
        ∫ s in Ioc 0 t, w.drift a (s, ω) c ∂timeMeasure := by
      let L : MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ := ContinuousLinearMap.proj c
      exact (L.integral_comp_comm ((hi a).mono_set (Ioc_subset_Ioc le_rfl ht))).symm
    rw [hm]
    calc
      _ = ∫ s in Ioc 0 t, (Iic (w.time ω)).indicator (fun s ↦ writer E a s ω c) s
          ∂timeMeasure := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht) hn]
          with s hs
        rw [hs a]
        by_cases hh : s ≤ w.time ω <;> simp [hh, writer]
      _ = _ := by
        rw [setIntegral_indicator measurableSet_Iic]
        have hset : Ioc 0 t ∩ Iic (w.time ω) = Ioc 0 (min t (w.time ω)) := by
          ext s
          simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
          tauto
        rw [hset]
  have hh := congrFun (he a t ht) c
  simp only [Pi.add_apply] at hh
  rw [hd] at hh
  unfold coordinateInnovation
  linarith only [hh]

def index (H : ℝ≥0) (k : ℕ) : ℕ := k + ⌈H⌉₊

theorem horizon_le_index (H : ℝ≥0) (k : ℕ) : H ≤ (index H k : ℝ≥0) :=
  (Nat.le_ceil H).trans (by exact_mod_cast Nat.le_add_left ⌈H⌉₊ k)

/-- Restrict a given original window to the requested horizon. There is
no assumption about a counterfactual world or an ordinary-floor solver. -/
def window (a : A) (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (H : ℝ≥0) (k : ℕ) :
    OriginalWindows.Window hB H (innovation E a b) (loading E a b) where
  time ω := min H ((E.equations.window (index H k)).time ω)
  time_le _ := min_le_left _ _
  stopping := by
    simpa only [WithTop.coe_min] using
      (isStoppingTime_const ℱ H).min (E.equations.window (index H k)).stopping
  row := horizonRow (horizon_le_index H k)
    (projectedRow (index H k) b ((E.equations.window (index H k)).rows a))
  row_native := by
    let w := E.equations.window (index H k)
    let f := projectedRow (index H k) b (w.rows a)
    have hc := ae_time_of_pred (ae_all_iff.mpr fun j ↦
      horizonRestrict_ae (horizon_le_index H k) (f j))
    have hp := ae_time_of_pred (projectedRow_coe (index H k) b (w.rows a))
    filter_upwards [hc, hp, w.rows_native] with ω hc hp hn
    filter_upwards [hc,
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl (horizon_le_index H k)) hp,
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl (horizon_le_index H k)) hn,
      ae_restrict_mem measurableSet_Ioc] with t hc hp hn ht j
    refine (hc j).trans ((hp j).trans ?_)
    change (∑ c, b c * w.rows a c j (t, ω)) =
      if t ≤ min H (w.time ω) then loading E a b (t, ω) j else 0
    by_cases hs : t ≤ w.time ω
    · simp only [hn, hs, ite_true, loading, le_min_iff, ht.2, true_and]
    · simp only [hn, hs, ite_false, mul_zero, Finset.sum_const_zero,
        le_min_iff, ht.2, true_and]
  path_native := by
    let w := E.equations.window (index H k)
    filter_upwards [rowCont_horizon hB (horizon_le_index H k)
      (projectedRow (index H k) b (w.rows a)),
      rowCont_projected hB (index H k) b (w.rows a), window_innovation E (index H k)]
      with ω hh hp he t ht
    rw [hh t, min_eq_left ht, hp t]
    unfold innovation
    apply Finset.sum_congr rfl
    intro c _
    have hn := congrArg (b c * ·) (he a t (ht.trans (horizon_le_index H k)) c).symm
    simpa only [← min_assoc, min_eq_left ht] using hn

theorem window_covers (a : A)
    (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∃ k, (window E a b H k).time ω = H := by
  filter_upwards [E.equations.coverage] with ω hc
  obtain ⟨j, hj⟩ := hc ⌈H⌉₊
  have hnj : ⌈H⌉₊ ≤ j := by exact_mod_cast hj.trans ((E.equations.window j).time_le ω)
  refine ⟨j - ⌈H⌉₊, ?_⟩
  change min H ((E.equations.window (index H (j - ⌈H⌉₊))).time ω) = H
  have hid : index H (j - ⌈H⌉₊) = j := Nat.sub_add_cancel hnj
  rw [hid]
  exact min_eq_left ((Nat.le_ceil H).trans hj)

end
end MindFormal.CountableScopeRepair.CompleteProjection
