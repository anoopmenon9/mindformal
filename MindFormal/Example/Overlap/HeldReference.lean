import MindFormal.Example.Overlap.TestActivity
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Construction of the held-matrix activity comparison for any measurable
test input. It is an analytic comparison; the actual learned mind is the
separate full own-noise run in TeachingEvent. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

theorem held_raw_lipschitz (B : Bank) (u x y : Fin 18 → ℝ) (i : Fin 18) :
    |heldRaw B u x i-heldRaw B u y i| ≤ n*K*‖x-y‖ := by
  have hterm (j : Fin 18) : |B.matrix i j*(x j-y j)| ≤ K*‖x-y‖ := by
    have hb : |B.matrix i j| ≤ K := by
      change |B.weight (edgeIndex i j)| ≤ K
      rw [abs_of_nonneg (B.nonnegative _)]
      exact (B.capped _).trans (by norm_num [K])
    have he : |x j-y j| ≤ ‖x-y‖ := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (x-y) j
    rw [abs_mul]
    exact mul_le_mul hb he (abs_nonneg _) (by norm_num [K])
  calc
    _ = |∑ j, B.matrix i j*(x j-y j)| := by
      simp only [heldRaw,mul_sub,Finset.sum_sub_distrib]
      congr 1
      ring
    _ ≤ ∑ j, |B.matrix i j*(x j-y j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 18, K*‖x-y‖ := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = _ := by norm_num [n]; ring

theorem held_target_lipschitz (B : Bank) (u x y : Fin 18 → ℝ) :
    ‖heldTarget B u x-heldTarget B u y‖ ≤ n^2*K*‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num [n,K])).mpr
  intro i
  have hh := normalizedTarget_lipschitz (g := gate) (by norm_num : (0 : ℝ) < 1)
    (fun j ↦ max (heldRaw B u x j) 0) (fun j ↦ max (heldRaw B u y j) 0)
    (fun j ↦ le_max_right _ _) (fun j ↦ le_max_right _ _) i
  change |heldTarget B u x i-heldTarget B u y i| ≤ _ at hh
  simp only [one_div,inv_one,one_mul] at hh
  have hs : (∑ j : Fin 18, |max (heldRaw B u x j) 0-max (heldRaw B u y j) 0|) ≤ n^2*K*‖x-y‖ := by
    calc
      _ ≤ ∑ _ : Fin 18, n*K*‖x-y‖ := Finset.sum_le_sum fun j _ ↦
        (abs_max_sub_max_le_abs _ _ 0).trans (held_raw_lipschitz B u x y j)
      _ = _ := by norm_num [n]; ring
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using hh.trans hs

def heldDrift (B : Bank) (u x : Fin 18 → ℝ) : Fin 18 → ℝ := heldTarget B u x-x

def heldLip : ℝ≥0 := ⟨1+n^2*K,by norm_num [n,K]⟩

theorem held_drift_lipschitz (B : Bank) (u : Fin 18 → ℝ) :
    LipschitzWith heldLip (heldDrift B u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  change ‖(heldTarget B u x-x)-(heldTarget B u y-y)‖ ≤ (1+n^2*K)*‖x-y‖
  rw [show (heldTarget B u x-x)-(heldTarget B u y-y) =
    (heldTarget B u x-heldTarget B u y)-(x-y) by abel]
  exact (norm_sub_le _ _).trans (by linarith [held_target_lipschitz B u x y])

theorem held_target_continuous (B : Bank) :
    Continuous (fun z : (Fin 18 → ℝ) × (Fin 18 → ℝ) ↦ heldTarget B z.1 z.2) := by
  have hr (i : Fin 18) : Continuous
      (fun z : (Fin 18 → ℝ) × (Fin 18 → ℝ) ↦ heldRaw B z.1 z.2 i) := by
    unfold heldRaw
    fun_prop
  have hp : Continuous (fun z : (Fin 18 → ℝ) × (Fin 18 → ℝ) ↦
      pool 1 (fun j ↦ max (heldRaw B z.1 z.2 j) 0)) := by
    unfold pool
    fun_prop
  apply continuous_pi
  intro i
  exact (((hr i).max continuous_const).div hp (fun z ↦
    (pool_pos 1 _ (by norm_num) (fun j ↦ le_max_right _ _)).ne')).sub
      continuous_const |>.max continuous_const

theorem held_drift_zero_bound (B : Bank) (u : Fin 18 → ℝ) : ‖heldDrift B u 0‖ ≤ 1 := by
  change ‖heldTarget B u 0-0‖ ≤ 1
  rw [sub_zero]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hb := normalizedTarget_bounds 1 gate (fun j ↦ max (heldRaw B u 0 j) 0) i
    (by norm_num) (by norm_num [gate]) (by norm_num [gate]) (fun j ↦ le_max_right _ _)
  change |normalizedTarget 1 gate (fun j ↦ max (heldRaw B u 0 j) 0) i| ≤ 1
  rw [abs_of_nonneg hb.1]
  exact hb.2.le.trans (by norm_num [gate])

/-- The comparison ODE exists; it is not supplied as a desired response.
The source's invariant-region, contraction and endpoint margins remain
additional particular-case theorems. -/
def heldReference (B : Bank) (u : ℝ → Fin 18 → ℝ) (hu : Measurable u) : ActivityReference B u := by
  have hH : 0 ≤ H := by norm_num [H]
  let b := fun t ↦ heldDrift B (u t)
  have hm : Measurable (Function.uncurry b) := by
    have hc : Continuous (fun z : (Fin 18 → ℝ) × (Fin 18 → ℝ) ↦ heldDrift B z.1 z.2) :=
      (held_target_continuous B).sub continuous_snd
    exact hc.measurable.comp ((hu.comp measurable_fst).prodMk measurable_snd)
  have hL : ∀ t ∈ Icc 0 H, LipschitzWith heldLip (b t) := fun t _ ↦ held_drift_lipschitz B (u t)
  have hM : ∀ t ∈ Icc 0 H, ‖b t 0‖ ≤ 1 := fun t _ ↦ held_drift_zero_bound B (u t)
  let hi := timeDrift_intervalIntegrable hH b hm hL 1 hM
  let hex := timeReflectedODE_global_lipschitz hH (fun _ : Fin 18 ↦ true) b hm hL 1 hM 0 0
  let x := Classical.choose hex
  have hx := (Classical.choose_spec hex).1
  exact ⟨x,hi x,hx⟩

end
end MindFormal.OverlapSource
