import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory Filter Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Every finite real entering value has small tails. No entering moment
assumption is added to the global recurrence statement. -/
theorem finite_value_tail (Y : Ω → ℝ) (hY : Measurable Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ,μ.real {ω | (M:ℝ) < Y ω} ≤ ε := by
  let S (m : ℕ) : Set Ω := {ω | (m:ℝ) < Y ω}
  have hS (m : ℕ) : MeasurableSet (S m) := measurableSet_lt measurable_const hY
  have hm : Antitone S := by
    intro m n hmn ω hω
    change (m:ℝ) < Y ω
    change (n:ℝ) < Y ω at hω
    exact (Nat.cast_le.mpr hmn).trans_lt hω
  have hi : (⋂ m,S m)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    obtain ⟨m,hm⟩ := exists_nat_gt (Y ω)
    exact (not_lt_of_ge hm.le) (mem_iInter.mp hω m)
  have ht := tendsto_measure_iInter_atTop (μ:=μ)
    (fun m ↦ (hS m).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  rw [hi,measure_empty] at ht
  have htr : Tendsto (fun m ↦ μ.real (S m)) atTop (𝓝 0) := by
    simpa only [measureReal_def,Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨M,hM⟩ := (htr.eventually (eventually_lt_nhds hε)).exists
  exact ⟨M,hM.le⟩

/-- A finite random entering term plus nonnegative allowances with a
uniform first-moment bound gives uniform tightness. Initial integrability
and independence of the allowance from the native target are unnecessary. -/
theorem uniform_tight_of_allowance (X U : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hY : Measurable Y) (a C : ℝ) (hC : 0 ≤ C)
    (hU : ∀ n,Integrable (U n) μ) (hU0 : ∀ n,0 ≤ᵐ[μ] U n)
    (hmean : ∀ n,(∫ ω,U n ω ∂μ) ≤ C)
    (hbound : ∀ n,∀ᵐ ω ∂μ,X n ω ≤ Y ω+a+U n ω) :
    ∀ ε : ℝ,0 < ε → ∃ R : ℝ,0 ≤ R ∧ ∀ n,μ.real {ω | R < X n ω} ≤ ε := by
  intro ε hε
  obtain ⟨M,hM⟩ := finite_value_tail (μ:=μ) Y hY (half_pos hε)
  let d := 2*(C+1)/ε
  have hd : 0 < d := div_pos (by positivity) hε
  have hdeq : d*(ε/2)=C+1 := by dsimp [d];field_simp
  refine ⟨(M:ℝ)+max a 0+d,by positivity,fun n ↦ ?_⟩
  have hmark := mul_meas_ge_le_integral_of_nonneg (hU0 n) (hU n) d
  have htail : μ.real {ω | d ≤ U n ω} ≤ ε/2 := by
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [hdeq]
    exact (hmark.trans (hmean n)).trans (by linarith)
  have hs : ∀ᵐ ω ∂μ,ω ∈ {ω | (M:ℝ)+max a 0+d < X n ω} →
      ω ∈ ({ω | (M:ℝ) < Y ω} ∪ {ω | d ≤ U n ω}) := by
    filter_upwards [hbound n] with ω hb hω
    by_contra hnot
    have hy : Y ω ≤ M := not_lt.mp (fun hy ↦ hnot (Or.inl hy))
    have hu : U n ω < d := not_le.mp (fun hu ↦ hnot (Or.inr hu))
    have ha := le_max_left a 0
    change (M:ℝ)+max a 0+d < X n ω at hω
    linarith
  have hm := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans
    (measureReal_union_le _ _)
  change μ.real {ω | (M:ℝ)+max a 0+d < X n ω} ≤
    μ.real {ω | (M:ℝ) < Y ω}+μ.real {ω | d ≤ U n ω} at hm
  linarith

end
end MindFormal.A641Awareness
