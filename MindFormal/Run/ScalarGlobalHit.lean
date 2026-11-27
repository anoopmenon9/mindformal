import MindFormal.Run.ScalarResidualGeometry
import MindFormal.Tools.HorizonGluing
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

/-- 02.20 / SE1, B6: restriction of a global continuous scalar path to a
closed finite horizon, preserving the endpoint and initial value. -/
def scalarRestriction (x : C(ℝ≥0, ℝ)) (H : ℝ≥0) : C(HorizonTime (H : ℝ), ℝ) :=
  ⟨fun t ↦ x ⟨t,t.property.1⟩, by fun_prop⟩

/-- 02.20 / SE1, B6: uncensored first-hit time, as the supremum of native
hit times censored at integer horizons. The sublevel theorem below identifies
this extended value with an actual attained hit, rather than just a limit. -/
def scalarGlobalHit (a : ℝ) (x : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (scalarCensoredHit (n : ℝ≥0).coe_nonneg a
    (scalarRestriction x n))

/-- 02.20 / SE1, B6 native earliestness. On any nonnegative horizon, a hit
of a continuous scalar path at t forces its censored native first-hit time
to be at most t. No hit-probability or monotonicity hypothesis is needed. -/
theorem scalarCensoredHit_le_of_hit {H : ℝ} (hH : 0 ≤ H) (a : ℝ)
    (x : C(HorizonTime H, ℝ)) (t : HorizonTime H) (ht : a ≤ x t) :
    scalarCensoredHit hH a x ≤ t := by
  by_contra hh
  exact (not_lt_of_ge ht) (scalarCensoredHit_before hH a x t (lt_of_not_ge hh))

/-- 02.20 / SE1, B6 exact uncensored native-hit identification. For any
global continuous scalar path, real level and nonnegative time t, the
supremum of integer-censored native hits is <=t exactly when the path
has met the level by t. This includes contact at t and initial hits. -/
theorem scalarGlobalHit_le_iff (a : ℝ) (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    scalarGlobalHit a x ≤ t ↔ ∃ s : ℝ≥0, s ≤ t ∧ a ≤ x s := by
  constructor
  · intro ht
    let n : ℕ := ⌈(t : ℝ)⌉₊+1
    have htn : (t : ℝ) < n := by dsimp [n]; have := Nat.le_ceil (t : ℝ); norm_cast; linarith
    let y := scalarRestriction x (n : ℝ≥0)
    have hcE := (le_iSup (fun k : ℕ ↦ ENNReal.ofReal
      (scalarCensoredHit (k : ℝ≥0).coe_nonneg a (scalarRestriction x k))) n).trans ht
    have hc : scalarCensoredHit (n : ℝ≥0).coe_nonneg a y ≤ t := by
      apply (ENNReal.ofReal_le_ofReal_iff t.coe_nonneg).mp
      simpa only [ENNReal.ofReal_coe_nnreal] using hcE
    cases he : (scalarNativeSearch (n : ℝ≥0).coe_nonneg a y).event with
    | none =>
      have hz : scalarCensoredHit (n : ℝ≥0).coe_nonneg a y = n := by
        simp [scalarCensoredHit,nativeHitTime,he]
      rw [hz] at hc
      exact False.elim (not_lt_of_ge hc htn)
    | some q =>
      have hq := (scalarNativeSearch (n : ℝ≥0).coe_nonneg a y).attained q.1 q.2 he
      have hqt : q.1 ≤ t := by
        simpa only [scalarCensoredHit,nativeHitTime,he,Option.elim_some,
          min_eq_right hq.2.1] using hc
      refine ⟨⟨q.1,hq.1⟩,hqt,?_⟩
      have hv := Set.IccExtend_val (n : ℝ≥0).coe_nonneg y ⟨q.1,hq.1,hq.2.1⟩
      have hh : a ≤ y.IccExtend (n : ℝ≥0).coe_nonneg q.1 := sub_nonneg.mp hq.2.2
      exact hv ▸ hh
  · rintro ⟨s,hst,hs⟩
    apply iSup_le
    intro n
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    by_cases hn : (n : ℝ) ≤ t
    · exact (scalarCensoredHit_bounds (n : ℝ≥0).coe_nonneg a _).2.trans hn
    · have hsn : (s : ℝ) ≤ n := (show (s : ℝ) ≤ t from hst).trans (le_of_not_ge hn)
      exact (scalarCensoredHit_le_of_hit (n : ℝ≥0).coe_nonneg a _
        ⟨s,s.coe_nonneg,hsn⟩ hs).trans hst

end
end MindFormal
