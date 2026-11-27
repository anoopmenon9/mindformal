import MindFormal.Example.Coholding.SourceReference
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: choose a finite epsilon and compute a full-state local Lipschitz
bound. The input and all native focus coordinates are included in the box. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def epsilon : ℚ := 1/10^18

theorem epsilon_positive : 0 < epsilon := by norm_num [epsilon]
theorem epsilon_small : epsilon ≤ 1/1000000 := by norm_num [epsilon]
theorem epsilon_admissible : epsilon ≤ 1/100 := by norm_num [epsilon]

def localBox : RationalMind.Var 3 1 Unit Unit → ℚ × ℚ
  | .inl (.inr (.inl _)) => (0,1)
  | .inl (.inr (.inr (.inr _))) => (0,1)
  | .inl _ => (-1,1)
  | .inr _ => (0,1)

set_option maxRecDepth 4000 in
theorem local_enclosure_check : ∀ joint c,
    (((data joint epsilon).driftE c).bound localBox).ok = true ∧
    (((data joint epsilon).driftE c).bound localBox).lip ≤ 1000000 := by
  decide +kernel

theorem state_in_local_box (joint : Bool) (q : Fin 3 → ℝ)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (z : State) (hz : PhysicalMindState z)
    (hn : ‖z‖ ≤ 1) :
    RExpr.InBox localBox (Sum.elim z (Sum.elim (sourceInput joint epsilon) q)) := by
  intro v
  have hc (c : Coord) : -1 ≤ z c ∧ z c ≤ 1 :=
    abs_le.mp ((norm_le_pi_norm z c).trans hn)
  rcases v with c | (i | i)
  · rcases c with ij | (i | (iba | il))
    · simpa [localBox] using hc (.inl ij)
    · simpa [localBox,mindActivity] using And.intro (hz.1 i) (hc (.inr (.inl i))).2
    · simpa [localBox] using hc (.inr (.inr (.inl iba)))
    · simpa [localBox,mindTrace] using And.intro (hz.2 il.1 il.2) (hc (.inr (.inr (.inr il)))).2
  · have hh := input_bounds joint (show (epsilon : ℝ) ∈ Icc (0 : ℝ) (1/1000000) by
      norm_num [epsilon]) i
    have hh1 : sourceInput joint epsilon i ∈ Icc (0 : ℝ) 1 :=
      ⟨hh.1,hh.2.trans (by norm_num [epsilon])⟩
    simpa [localBox] using hh1
  · simpa [localBox] using hq i

theorem local_drift_lipschitz (joint : Bool) (e : ℝ) (q : Fin 3 → ℝ)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (z y : State)
    (hz : PhysicalMindState z) (hy : PhysicalMindState y)
    (hnz : ‖z‖ ≤ 1) (hny : ‖y‖ ≤ 1) :
    ‖assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
        (sourceInput joint epsilon) q z-
      assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
        (sourceInput joint epsilon) q y‖ ≤ 1000000*‖z-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 1000000*‖z-y‖)).mpr
  intro c
  change |assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
      (sourceInput joint epsilon) q z c-
    assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
      (sourceInput joint epsilon) q y c| ≤ _
  have hc := local_enclosure_check joint c
  have heq (s : State) (hs : PhysicalMindState s) :
      assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
        (sourceInput joint epsilon) q s c =
      ((data joint epsilon).driftE c).eval
        (Sum.elim s (Sum.elim (sourceInput joint epsilon) q)) :=
    (data joint epsilon).drift_eval (data_admissible joint epsilon epsilon_positive epsilon_admissible)
      _ _ _ hs.2 c
  rw [heq z hz,heq y hy]
  have hh := (RExpr.bound_sound localBox ((data joint epsilon).driftE c) hc.1).2
    _ _ ‖z-y‖ (state_in_local_box joint q hq z hz hnz)
      (state_in_local_box joint q hq y hy hny) (by
        intro v
        rcases v with c | (i | i)
        · exact norm_le_pi_norm (z-y) c
        · simpa only [Sum.elim_inr,Sum.elim_inl,sub_self,abs_zero] using norm_nonneg (z-y)
        · simpa only [Sum.elim_inr,sub_self,abs_zero] using norm_nonneg (z-y))
  have hl : ((((data joint epsilon).driftE c).bound localBox).lip : ℝ) ≤ 1000000 := by
    exact_mod_cast hc.2
  exact hh.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

theorem reference_norm_bound (joint : Bool)
    (t : HorizonTime (horizon epsilon epsilon_positive.le : ℝ)) :
    ‖(reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ 1/5 := by
  have hh := window_box epsilon_positive.le epsilon_small t
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/5)).mpr
  intro c
  change |approximate joint epsilon t c| ≤ 1/5
  rw [abs_of_nonneg (coordinate_bounds joint hh.1 hh.2 c).1]
  exact (coordinate_bounds joint hh.1 hh.2 c).2

theorem local_complete_residual (joint : Bool) (e : ℝ) (q : Fin 3 → ℝ)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (t : HorizonTime (horizon epsilon epsilon_positive.le : ℝ)) (z : State)
    (hz : PhysicalMindState z)
    (hclose : ‖z-(reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ 1/5) :
    ‖assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
        (sourceInput joint epsilon) q z-
      (reference joint epsilon epsilon_positive.le epsilon_small).forcing t‖ ≤
    1000000*‖z-(reference joint epsilon epsilon_positive.le epsilon_small).path t‖+
      1000000*(epsilon : ℝ)^2 := by
  let y := (reference joint epsilon epsilon_positive.le epsilon_small).path t
  have hn := reference_norm_bound joint t
  have hy : PhysicalMindState y := by
    have hh := window_box epsilon_positive.le epsilon_small t
    exact reference_physical joint hh.1 hh.2
  have hz1 : ‖z‖ ≤ 1 := by
    have hh := norm_add_le (z-y) y
    rw [sub_add_cancel] at hh
    linarith
  have he := local_drift_lipschitz joint e q hq z y hz hy hz1 (hn.trans (by norm_num))
  have hr := full_drift_residual_bound joint epsilon epsilon_positive epsilon_small e q hq t
  exact (norm_sub_le_norm_sub_add_norm_sub (assembledDrift _ _ _ z) (assembledDrift _ _ _ y) _).trans
    (add_le_add he hr)

end
end MindFormal.CoholdingSource
