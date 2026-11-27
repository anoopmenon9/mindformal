import MindFormal.Tools.A695LearningValue.PoolContraction
import MindFormal.Example.Overlap.ReducedDynamics
import MindFormal.Example.Overlap.EquilibriumMargins

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set OverlapSource
open scoped BigOperators

def overlapState (d : Fin 4) (A t : ℝ) : Fin 3 → ℝ :=
  ![sourceX d A t, sourceZ d A t, nineFlow (nineCue d A) t 0]

def overlapCenter (A k P : ℝ) : Fin 3 → ℝ :=
  ![reducedS A P + k * sharedActivity A P, k * sharedActivity A P,
    equilibriumTarget A P]

theorem overlap_center_pool {A k P : ℝ} (hF : poolEquation A k P = 0) :
    pool3 A (overlapCenter A k P) = P := by
  simp only [pool3, overlapCenter, Matrix.cons_val_zero]
  unfold poolEquation at hF
  linarith

theorem overlap_shared_bounds {A P : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100))
    (hP : P ∈ Icc (7 / 2 : ℝ) (43 / 10)) :
    0 < reducedS A P ∧ sharedActivity A P ∈ Icc 0 1 := by
  have hP0 : 0 < P := by linarith [hP.1]
  have hP2 : 0 < P - 2 := by linarith [hP.1]
  have hn := shared_numerator_positive hA hP
  have hs : reducedS A P ≤ 1 / 2 := by
    unfold reducedS
    have hh : (A + 11 / 10) / P ≤ 31 / 50 :=
      (div_le_iff₀ hP0).mpr (by linarith [hA.2, hP.1])
    linarith
  refine ⟨by nlinarith [hP.1], div_nonneg hn.le hP2.le, ?_⟩
  exact (div_le_iff₀ hP2).mpr (by linarith [hP.1])

theorem overlap_center_region {A k P : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) (hk : k ∈ Icc (0 : ℝ) 2)
    (hP : P ∈ Icc (7 / 2 : ℝ) (43 / 10)) (hF : poolEquation A k P = 0) :
    overlapCenter A k P ∈ region3 A k := by
  have hs := overlap_shared_bounds hA hP
  refine ⟨add_nonneg hs.1.le (mul_nonneg hk.1 hs.2.1), ?_, ?_⟩
  · change k * sharedActivity A P ∈ Icc 0 k
    exact ⟨mul_nonneg hk.1 hs.2.1, (mul_le_mul_of_nonneg_left hs.2.2 hk.1).trans_eq (mul_one k)⟩
  · rw [overlap_center_pool hF]
    exact hP.1

theorem overlap_center_fixed {A k P : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) (hk : k ∈ Icc (0 : ℝ) 2)
    (hP : P ∈ Icc (7 / 2 : ℝ) (43 / 10)) (hF : poolEquation A k P = 0) :
    target3 A k (overlapCenter A k P) = overlapCenter A k P := by
  have hP0 : P ≠ 0 := by linarith [hP.1]
  have hP2 : P - 2 ≠ 0 := by linarith [hP.1]
  have hy : (P - 2) * sharedActivity A P = reducedS A P - (3 / 50) * P := by
    unfold sharedActivity
    field_simp
  have he : (k * (reducedS A P + k * sharedActivity A P) +
      (2 - k) * (k * sharedActivity A P)) / P - (3 / 50) * k =
      k * sharedActivity A P := by
    apply (sub_eq_iff_eq_add).mpr
    apply (div_eq_iff hP0).mpr
    nlinarith [congrArg (fun x : ℝ ↦ k * x) hy]
  have ha : associate3 A k (overlapCenter A k P) = k * sharedActivity A P := by
    unfold associate3
    rw [overlap_center_pool hF]
    change max ((k * (reducedS A P + k * sharedActivity A P) +
      (2 - k) * (k * sharedActivity A P)) / P - (3 / 50) * k) 0 = _
    rw [he, max_eq_left (mul_nonneg hk.1 (overlap_shared_bounds hA hP).2.1)]
  unfold target3
  rw [overlap_center_pool hF, ha]
  rfl

theorem nine_coordinate_le_one (u : Fin 9 → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H)
    (i : Fin 9) : nineFlow u t i ≤ 1 := by
  have hh : nineFlow u t i ≤ ∑ j, nineFlow u t j :=
    Finset.single_le_sum (fun j _ ↦ nine_flow_nonnegative u t j) (Finset.mem_univ i)
  exact hh.trans ((nine_flow_total_bound u ht).trans (by norm_num))

theorem overlap_state_region (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) (ht : t ∈ Icc (1 : ℝ) H) :
    overlapState d A t ∈ region3 A ((d.val : ℝ) - 1) := by
  have ht0 : t ∈ Icc (0 : ℝ) H := ⟨by linarith [ht.1], ht.2⟩
  have hk1 : (1 : ℝ) ≤ d.val := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd)
  have hk : 0 ≤ (d.val : ℝ) - 1 := by linarith
  refine ⟨source_x_nonnegative d A t, ?_, ?_⟩
  · change sourceZ d A t ∈ Icc 0 ((d.val : ℝ) - 1)
    rw [source_z_multiplier d hd hA ht0]
    exact ⟨mul_nonneg hk (nine_flow_nonnegative _ _ _),
      (mul_le_mul_of_nonneg_left (nine_coordinate_le_one _ ht0 4) hk).trans_eq (mul_one _)⟩
  · change 7 / 2 ≤ 1 + A + 11 / 10 + 2 * sourceX d A t
    rw [← source_pool_exact d hd hA ht0]
    exact (source_pool_after_one d hd hA ht).le

theorem overlap_state_continuous (d : Fin 4) (A : ℝ) : Continuous (overlapState d A) := by
  have hc := nine_flow_continuous (nineCue d A)
  unfold overlapState sourceX sourceS sourceZ
  fun_prop

theorem overlap_associate_target (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) (ht : t ∈ Icc (0 : ℝ) H) :
    associate3 A ((d.val : ℝ) - 1) (overlapState d A t) =
      max ((((d.val : ℝ) - 1) * sourceS d A t + 2 * sourceZ d A t) /
        sourcePool d A t - (3 / 50) * ((d.val : ℝ) - 1)) 0 := by
  have hp : pool3 A (overlapState d A t) = sourcePool d A t :=
    (source_pool_exact d hd hA ht).symm
  unfold associate3
  rw [hp]
  congr 2
  change (((d.val : ℝ) - 1) * sourceX d A t +
    (2 - ((d.val : ℝ) - 1)) * sourceZ d A t) / sourcePool d A t = _
  unfold sourceX
  ring

theorem overlap_state_derivative (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) (ht : t ∈ Ico (0 : ℝ) H) :
    HasDerivWithinAt (overlapState d A)
      (target3 A ((d.val : ℝ) - 1) (overlapState d A t) - overlapState d A t) (Ici t) t := by
  have hs := source_s_derivative d hd hA ht
  have hz := source_z_closed_derivative d hd hA ht
  have h0 := nine_flow_derivative (nineCue d A) 0 ht
  have ht0 : t ∈ Icc (0 : ℝ) H := ⟨ht.1, ht.2.le⟩
  have hp : pool3 A (overlapState d A t) = sourcePool d A t :=
    (source_pool_exact d hd hA ht0).symm
  have hsource := source_target_active d hA ht0 (i := 0) (by decide)
    (by rw [nine_cue_target]; exact hA.1)
  rw [nine_cue_target] at hsource
  have ha := overlap_associate_target d hd hA ht0
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivWithinAt (sourceX d A)
      ((A + 11 / 10) / pool3 A (overlapState d A t) - 3 / 25 +
        associate3 A ((d.val : ℝ) - 1) (overlapState d A t) - sourceX d A t) (Ici t) t
    rw [hp, ha]
    convert hs.add hz using 1
    · rfl
    · unfold sourceX
      ring
  · change HasDerivWithinAt (sourceZ d A)
      (associate3 A ((d.val : ℝ) - 1) (overlapState d A t) - sourceZ d A t) (Ici t) t
    rw [ha]
    exact hz
  · change HasDerivWithinAt (fun s ↦ nineFlow (nineCue d A) s 0)
      (A / pool3 A (overlapState d A t) - 3 / 50 - nineFlow (nineCue d A) t 0) (Ici t) t
    rw [hp, ← hsource]
    exact h0

theorem overlap_state_bounds (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) (ht : t ∈ Icc (0 : ℝ) H)
    (i : Fin 3) : overlapState d A t i ∈ Icc (0 : ℝ) 2 := by
  have hS : 0 ≤ sourceS d A t := add_nonneg (nine_flow_nonnegative _ _ _)
    (nine_flow_nonnegative _ _ _)
  have hZ : 0 ≤ sourceZ d A t := Finset.sum_nonneg (fun _ _ ↦ nine_flow_nonnegative _ _ _)
  have hX : sourceX d A t ≤ 1 := by
    have hp := source_pool_upper d hA ht
    rw [source_pool_exact d hd hA ht] at hp
    linarith [hA.1]
  fin_cases i
  · exact ⟨source_x_nonnegative d A t, hX.trans (by norm_num)⟩
  · exact ⟨hZ, by change sourceZ d A t ≤ 2; unfold sourceX at hX; linarith⟩
  · exact ⟨nine_flow_nonnegative _ _ _, (nine_coordinate_le_one _ ht 0).trans (by norm_num)⟩

theorem overlap_center_bounds {A k P : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) (hk : k ∈ Icc (0 : ℝ) 2)
    (hP : P ∈ Icc (7 / 2 : ℝ) (43 / 10)) (hF : poolEquation A k P = 0)
    (i : Fin 3) : overlapCenter A k P i ∈ Icc (0 : ℝ) 2 := by
  have hr := overlap_center_region hA hk hP hF
  have hs := (overlap_shared_bounds hA hP).1
  have hX : overlapCenter A k P 0 ≤ 1 := by
    have hh := overlap_center_pool hF
    unfold pool3 at hh
    linarith [hP.2, hA.1]
  fin_cases i
  · exact ⟨hr.1, hX.trans (by norm_num)⟩
  · exact ⟨hr.2.1.1, hr.2.1.2.trans hk.2⟩
  · change A / P - 3 / 50 ∈ Icc (0 : ℝ) 2
    have hp : 0 < P := by linarith [hP.1]
    exact ⟨sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by nlinarith [hA.1, hP.2])),
      by have hh : A / P ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [hA.2, hP.1]); linarith⟩

/-- A finite-time bound for the constructed nine-flow, derived from its
actual ODE, pool entry, and the common target map's strict contraction. -/
theorem overlap_convergence (d : Fin 4) (hd : 0 < d.val) {A P : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100))
    (hP : P ∈ Icc (7 / 2 : ℝ) (43 / 10))
    (hF : poolEquation A ((d.val : ℝ) - 1) P = 0) :
    ∀ t ∈ Icc (1 : ℝ) H,
      ‖overlapState d A t - overlapCenter A ((d.val : ℝ) - 1) P‖ ≤
        2 * Real.exp (-(7 / 100) * (t - 1)) := by
  have hk : ((d.val : ℝ) - 1) ∈ Icc (0 : ℝ) 2 ∧
      (((d.val : ℝ) - 1) = 0 ∨ 1 ≤ (d.val : ℝ) - 1) := by
    fin_cases d <;> norm_num at *
  have hc := overlap_center_region hA hk.1 hP hF
  have hi : ‖overlapState d A 1 - overlapCenter A ((d.val : ℝ) - 1) P‖ ≤ 2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
    intro i
    have hu := overlap_state_bounds d hd hA (by norm_num [H] : (1 : ℝ) ∈ Icc (0 : ℝ) H) i
    have hv := overlap_center_bounds hA hk.1 hP hF i
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hh := fixed_target_contraction (target3 A ((d.val : ℝ) - 1))
    (region3 A ((d.val : ℝ) - 1)) (overlapCenter A ((d.val : ℝ) - 1) P)
    (overlap_center_fixed hA hk.1 hP hF) (q := 93 / 100) (δ := 2) (r := 3)
    (by norm_num [H] : (1 : ℝ) ≤ H) (by norm_num) (by norm_num) (by norm_num)
    (fun z hz ↦ target3_lipschitz hA hk.1.1 hk.1.2 hk.2 hz hc)
    (overlapState d A) (overlap_state_continuous d A).continuousOn
    (fun t ht ↦ overlap_state_derivative d hd hA ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht ↦ overlap_state_region d hd hA ⟨ht.1, ht.2.le⟩) hi
  simpa only [show (93 / 100 : ℝ) - 1 = -(7 / 100) by norm_num] using hh

theorem overlap_exp_margin : 2 * Real.exp (-14) < (1 / 100000 : ℝ) := by
  have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 14) 12
  have hE : (200000 : ℝ) < Real.exp 14 := by
    norm_num [Finset.sum_range_succ] at hh
    linarith
  rw [Real.exp_neg]
  change 2 / Real.exp 14 < _
  exact (div_lt_iff₀ (Real.exp_pos 14)).mpr (by linarith)

/-- The formerly missing finite-time margin: the source coordinate of
the constructed flow is within 1e-5 of the checked active equilibrium. -/
theorem overlap_source_at_201 (d : Fin 4) (hd : 0 < d.val) {A P : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100))
    (hP : P ∈ Icc (7 / 2 : ℝ) (43 / 10))
    (hF : poolEquation A ((d.val : ℝ) - 1) P = 0) :
    |nineFlow (nineCue d A) 201 0 - equilibriumTarget A P| < 1 / 100000 := by
  have hn := overlap_convergence d hd hA hP hF 201 (by norm_num [H])
  have hi := norm_le_pi_norm (overlapState d A 201 -
    overlapCenter A ((d.val : ℝ) - 1) P) 2
  change |nineFlow (nineCue d A) 201 0 - equilibriumTarget A P| ≤ _ at hi
  refine (hi.trans hn).trans_lt ?_
  norm_num
  exact overlap_exp_margin

end
end MindFormal.A695LearningValue
