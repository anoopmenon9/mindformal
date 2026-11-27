import MindFormal.Example.A695LearningValue.HelperReference

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory OverlapSource Filter
open scoped Topology BigOperators

def helperPostFlow (dual : Bool) : ℝ → Fin 18 → ℝ :=
  (helperPost dual).IccExtend (by norm_num [helperCut, H])

theorem helper_post_flow_initial (dual : Bool) (i : Fin 18) :
    helperPostFlow dual 0 i = if i.val < 2 then (91 / 300) * (1 - Real.exp (-2)) else 0 := by
  change (helperPost dual).IccExtend _ 0 i = _
  rw [show (helperPost dual).IccExtend (by norm_num [helperCut, H]) 0 =
    helperPost dual ⟨0, by norm_num [helperCut, H]⟩ from Set.IccExtend_val (by norm_num [helperCut, H]) (helperPost dual)
      ⟨0, by norm_num [helperCut, H]⟩]
  exact helper_post_initial dual i

theorem helper_post_flow_continuous (dual : Bool) : Continuous (helperPostFlow dual) :=
  ((helperPost dual).IccExtend (by norm_num [helperCut, H])).continuous

theorem helper_post_flow_nonnegative (dual : Bool) (s : ℝ) (i : Fin 18) :
    0 ≤ helperPostFlow dual s i :=
  (helper_post_dynamics dual i).nonnegative (projIcc 0 _ (by norm_num [helperCut, H]) s)

theorem helper_post_flow_derivative (dual : Bool) (i : Fin 18) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (H - (helperCut : ℝ))) :
    HasDerivWithinAt (fun s ↦ helperPostFlow dual s i)
      (heldTarget helperBank (helperRetention dual) (helperPostFlow dual t) i -
        helperPostFlow dual t i) (Ici t) t := by
  let q := fun s ↦ heldTarget helperBank (helperRetention dual) (helperPostFlow dual s) i
  have hq : Continuous q := (continuous_apply i).comp ((held_target_continuous helperBank).comp
    (continuous_const.prodMk (helper_post_flow_continuous dual)))
  have he (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (H - (helperCut : ℝ))) :
      helperPostFlow dual s i = ReflectedLinear.response q
        (helperPost dual ⟨0, by norm_num [helperCut, H]⟩ i) s := by
    rw [show helperPostFlow dual s = helperPost dual ⟨s, hs⟩ from Set.IccExtend_val (by norm_num [helperCut, H]) (helperPost dual) ⟨s, hs⟩]
    exact helper_post_response dual i ⟨s, hs⟩
  have hd := (ReflectedLinear.response_derivative hq
    (helperPost dual ⟨0, by norm_num [helperCut, H]⟩ i) t).hasDerivWithinAt (s := Ici t)
  have hd' : HasDerivWithinAt (fun s ↦ helperPostFlow dual s i)
      (q t - ReflectedLinear.response q (helperPost dual ⟨0, by norm_num [helperCut, H]⟩ i) t)
        (Ici t) t := by
    refine hd.congr_of_eventuallyEq ?_ (he t ⟨ht.1, ht.2.le⟩)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds ht.2)] with s hst hsH
    exact he s ⟨ht.1.trans hst, hsH.le⟩
  rw [← he t ⟨ht.1, ht.2.le⟩] at hd'
  exact hd'

theorem helper_post_flow_le_one (dual : Bool) (i : Fin 18) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (H - (helperCut : ℝ))) : helperPostFlow dual t i ≤ 1 := by
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s ↦ helperPostFlow dual s i)
    (f' := fun s ↦ heldTarget helperBank (helperRetention dual) (helperPostFlow dual s) i -
      helperPostFlow dual s i)
    (a := 0) (b := H - (helperCut : ℝ)) (B := fun _ ↦ (1 : ℝ)) (B' := fun _ ↦ (0 : ℝ))
    ((continuous_apply i).comp (helper_post_flow_continuous dual)).continuousOn
    (fun s hs ↦ helper_post_flow_derivative dual i hs) ?_
    (fun s ↦ hasDerivAt_const s _) ?_ ht
  · rw [helper_post_flow_initial]
    split_ifs <;> nlinarith [Real.exp_pos (-2)]
  · intro s _ heq
    have hb := (normalizedTarget_bounds 1 gate
      (fun j ↦ max (heldRaw helperBank (helperRetention dual) (helperPostFlow dual s) j) 0) i
      (by norm_num) (by norm_num [gate]) (by norm_num [gate]) (fun _ ↦ le_max_right _ _)).2
    change heldTarget helperBank (helperRetention dual) (helperPostFlow dual s) i < 1 - gate at hb
    rw [heq]
    norm_num [gate] at hb
    linarith

theorem helper_post_D_equal (dual : Bool) (t : HorizonTime (H - (helperCut : ℝ))) :
    helperPost dual t 2 = helperPost dual t 3 := by
  rw [helper_post_response dual 2, helper_post_response dual 3,
    helper_post_initial dual 2, helper_post_initial dual 3]
  simp only [show (2 : Fin 18).val = 2 from rfl, show (3 : Fin 18).val = 3 from rfl,
    show ¬(2 : ℕ) < 2 by decide, show ¬(3 : ℕ) < 2 by decide, ite_false]
  have hq : (fun s ↦ heldTarget helperBank (helperRetention dual) (helperPostFlow dual s) 2) =
      (fun s ↦ heldTarget helperBank (helperRetention dual) (helperPostFlow dual s) 3) := by
    funext s
    have hr : heldRaw helperBank (helperRetention dual) (helperPostFlow dual s) 2 =
        heldRaw helperBank (helperRetention dual) (helperPostFlow dual s) 3 := by
      norm_num [helper_raw, helperRetention]
    unfold heldTarget normalizedTarget
    dsimp only
    rw [hr]
  change ReflectedLinear.response (fun s ↦ heldTarget helperBank (helperRetention dual)
    (helperPostFlow dual s) 2) 0 t = ReflectedLinear.response
    (fun s ↦ heldTarget helperBank (helperRetention dual) (helperPostFlow dual s) 3) 0 t
  rw [hq]

theorem helper_post_flow_D_equal (dual : Bool) (s : ℝ) :
    helperPostFlow dual s 2 = helperPostFlow dual s 3 :=
  helper_post_D_equal dual (projIcc 0 _ (by norm_num [helperCut, H]) s)

def helperPool (dual : Bool) (x : Fin 18 → ℝ) : ℝ :=
  pool 1 (fun j ↦ max (heldRaw helperBank (helperRetention dual) x j) 0)

theorem helper_dual_pool (x : Fin 18 → ℝ) (hx2 : 0 ≤ x 2) (hx3 : 0 ≤ x 3) :
    helperPool true x = 2 + 4 * (x 2 + x 3) := by
  have hn : 0 ≤ 2 * (x 2 + x 3) := by linarith
  norm_num [helperPool, pool, helper_raw, helperRetention, Fin.sum_univ_succ, max_eq_left hn]
  ring

theorem helper_dual_D_target {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (H - (helperCut : ℝ))) :
    heldTarget helperBank (helperRetention true) (helperPostFlow true t) 2 =
      (1 / 2) / (2 + 8 * helperPostFlow true t 2) - 3 / 100 := by
  let d := helperPostFlow true t 2
  have hn : 0 ≤ d := helper_post_flow_nonnegative true t 2
  have hb : d ≤ 1 := helper_post_flow_le_one true 2 ht
  have hp : 0 < 2 + 8 * d := by linarith
  have htgt : 0 < (1 / 2) / (2 + 8 * d) - 3 / 100 := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ hp).mpr
    linarith
  change max (max (heldRaw helperBank (helperRetention true) (helperPostFlow true t) 2) 0 /
    helperPool true (helperPostFlow true t) - gate) 0 = _
  rw [helper_dual_pool _ (helper_post_flow_nonnegative true t 2)
    (helper_post_flow_nonnegative true t 3), ← helper_post_flow_D_equal true t]
  norm_num [helper_raw, helperRetention, gate]
  convert max_eq_left htgt.le using 1
  dsimp [d]
  congr 2
  ring

theorem helper_dual_T_target (x : Fin 18 → ℝ) (hx2 : 0 ≤ x 2) (hx3 : 0 ≤ x 3)
    (i : Fin 18) (hi : i.val < 2) :
    heldTarget helperBank (helperRetention true) x i =
      max (2 * (x 2 + x 3) / (2 + 4 * (x 2 + x 3)) - 3 / 100) 0 := by
  have hnot : ¬(2 ≤ i.val ∧ i.val < 4) := by omega
  change max (max (heldRaw helperBank (helperRetention true) x i) 0 / helperPool true x - gate) 0 = _
  rw [helper_dual_pool x hx2 hx3]
  have hr : heldRaw helperBank (helperRetention true) x i = 2 * (x 2 + x 3) := by
    simp [helper_raw, helperRetention, hi, hnot]
  rw [hr, max_eq_left (by linarith : 0 ≤ 2 * (x 2 + x 3))]
  rfl

end
end MindFormal.A695LearningValue
