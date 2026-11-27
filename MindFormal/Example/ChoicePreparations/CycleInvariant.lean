import MindFormal.Example.ChoicePreparations.CycleDynamics

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two-dimensional region is derived on the original run from
integral barriers, including all native focus discontinuities. -/
theorem invariant (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3)
    {z : Ω} (hz : (experiment G hG m).own.data.toPhysicalNoiseData.Good z)
    (hb : ∀ t ∈ Icc (0:ℝ) (3/10), InBox (((experiment G hG m).supportHistory z).state t))
    (hn : ∀ t ∈ Icc (0:ℝ) (3/10), ∀ c,
      |((experiment G hG m).supportHistory z).driver t.toNNReal c| < allowance c) :
    ∀ t ∈ Icc (0:ℝ) (3/10),
      ((experiment G hG m).supportHistory z).targetConv (left m) t ≤ 19/100 ∧
      ((experiment G hG m).supportHistory z).targetConv (left m) t -
        ((experiment G hG m).supportHistory z).targetConv (right m) t ≤ 2/25 := by
  let D := (experiment G hG m).supportHistory z
  let a := D.targetConv (left m)
  let b := D.targetConv (right m)
  let f : ℝ≥0 → Bool → ℝ := fun t c ↦
    if c then a (min (t:ℝ) (3/10))-b (min (t:ℝ) (3/10)) else a (min (t:ℝ) (3/10))
  let cap : Bool → ℝ := fun c ↦ if c then 2/25 else 19/100
  have hca : ContinuousOn a (Icc 0 (3/10)) := filter_continuous G hG m z (left m) (by norm_num)
  have hcb : ContinuousOn b (Icc 0 (3/10)) := filter_continuous G hG m z (right m) (by norm_num)
  have hfa : Continuous fun t : ℝ≥0 ↦ a (min (t:ℝ) (3/10)) :=
    hca.comp_continuous (continuous_subtype_val.min continuous_const)
      (fun t ↦ ⟨le_min t.coe_nonneg (by norm_num), min_le_right _ _⟩)
  have hfb : Continuous fun t : ℝ≥0 ↦ b (min (t:ℝ) (3/10)) :=
    hcb.comp_continuous (continuous_subtype_val.min continuous_const)
      (fun t ↦ ⟨le_min t.coe_nonneg (by norm_num), min_le_right _ _⟩)
  have ha0 : a 0=0 := filter_zero G hG m z (left m)
  have hb0 : b 0=0 := filter_zero G hG m z (right m)
  have hstrict : ∀ t ≤ (3/10:ℝ≥0), (∀ s ≤ t, ∀ c, f s c ≤ cap c) →
      ∀ s ≤ t, ∀ c, f s c < cap c := by
    intro t ht hp s hs c
    have htR : (t:ℝ) ≤ 3/10 := by exact_mod_cast ht
    have hsR : (s:ℝ) ≤ t := by exact_mod_cast hs
    have hsH : (s:ℝ) ≤ 3/10 := hsR.trans htR
    have hpre (r : ℝ) (hr : r ∈ Icc 0 (s:ℝ)) : a r ≤ 19/100 ∧ a r-b r ≤ 2/25 := by
      have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans hsR)
      have hA := hp r.toNNReal hrt false
      have hB := hp r.toNNReal hrt true
      have hrH : r ≤ 3/10 := hr.2.trans hsH
      simpa only [f, cap, Bool.false_eq_true, ite_false, ite_true,
        Real.coe_toNNReal r hr.1, min_eq_left hrH] using And.intro hA hB
    have hA : a s ≤ 189/1000 := by
      apply integral_cap s.coe_nonneg a (fun r ↦ 100*(D.target (left m) r-a r))
        (hca.mono (Icc_subset_Icc le_rfl hsH))
        (filter_drift_integrable G hG m z (left m) le_rfl s.coe_nonneg)
        (fun r hr ↦ filter_increment G hG m z (left m) hr.1 hr.2)
        (by rw [ha0]; norm_num)
      intro r hr hpos
      have hrH : r ∈ Icc (0:ℝ) (3/10) := ⟨hr.1, hr.2.trans hsH⟩
      have hl := actual_loads G hG m hz hb hn hrH
      have hR0 := rest_nonneg m (D.J r) (fun i ↦ load_nonnegative G hG m z i r)
      have htgt := upper_edge ⟨hpos.le, (hpre r hr).1⟩
        (filter_bounds G hG m z (right m) hr.1).2 (hpre r hr).2
        (load_nonnegative G hG m z (left m) r) hR0 hl.2.1 hl.2.2.1
      rw [← target_formula G hG m z (left m) r] at htgt
      change D.target (left m) r ≤ 9/50 at htgt
      nlinarith
    have hB : a s-b s ≤ 79/1000 := by
      apply integral_cap s.coe_nonneg (fun r ↦ a r-b r)
        (fun r ↦ 100*(D.target (left m) r-a r)-100*(D.target (right m) r-b r))
        ((hca.sub hcb).mono (Icc_subset_Icc le_rfl hsH))
        ((filter_drift_integrable G hG m z (left m) le_rfl s.coe_nonneg).sub
          (filter_drift_integrable G hG m z (right m) le_rfl s.coe_nonneg))
        (fun r hr ↦ by
          rw [intervalIntegral.integral_sub
            (filter_drift_integrable G hG m z (left m) hr.1 hr.2)
            (filter_drift_integrable G hG m z (right m) hr.1 hr.2)]
          have heA := filter_increment G hG m z (left m) hr.1 hr.2
          have heB := filter_increment G hG m z (right m) hr.1 hr.2
          change a s-a r = _ at heA
          change b s-b r = _ at heB
          linarith)
        (by rw [ha0,hb0]; norm_num)
      intro r hr hpos
      have hrH : r ∈ Icc (0:ℝ) (3/10) := ⟨hr.1, hr.2.trans hsH⟩
      have hl := actual_loads G hG m hz hb hn hrH
      have hR0 := rest_nonneg m (D.J r) (fun i ↦ load_nonnegative G hG m z i r)
      have htgt := difference_edge (hpre r hr).1
        (filter_bounds G hG m z (right m) hr.1).1 ⟨hpos.le, (hpre r hr).2⟩
        ⟨hR0, rest_bound G hG m hz hb hn hrH⟩ ⟨hl.1, hl.2.1⟩ hl.2.2
      rw [← target_formula G hG m z (left m) r,
        ← target_formula G hG m z (right m) r] at htgt
      change D.target (left m) r-D.target (right m) r ≤ 79/1000 at htgt
      nlinarith
    cases c <;> dsimp [f, cap] <;> rw [min_eq_left hsH] <;> linarith
  have h := continuous_prefix_barrier f cap
    (fun c ↦ by
      cases c
      · exact hfa
      · exact hfa.sub hfb)
    (fun c ↦ by cases c <;> norm_num [f,cap,ha0,hb0]) hstrict
  intro t ht
  have htN : t.toNNReal ≤ (3/10:ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hA := (h t.toNNReal htN false).le
  have hB := (h t.toNNReal htN true).le
  simpa only [f,cap,Bool.false_eq_true,ite_false,ite_true,
    Real.coe_toNNReal t ht.1,min_eq_left ht.2] using And.intro hA hB

end
end MindFormal.ChoicePreparations.Cycle
