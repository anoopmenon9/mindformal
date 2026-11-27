import MindFormal.Example.A695LearningValue.OverlapConvergence

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set OverlapSource
open scoped BigOperators

/-- Two active targets pay two gates in the single common pool. -/
theorem normalized_sum_two {I : Type*} [Fintype I]
    {g : ℝ} (hg : 0 ≤ g) (J : I → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (a b : I) (hab : a ≠ b) (ha : 0 < normalizedTarget 1 g J a)
    (hb : 0 < normalizedTarget 1 g J b) :
    (∑ i, normalizedTarget 1 g J i) < 1 - 2 * g := by
  classical
  have hp : 0 < pool 1 J := pool_pos 1 J (by norm_num) hJ
  have ht (i : I) : normalizedTarget 1 g J i ≤ J i / pool 1 J :=
    max_le (sub_le_self _ hg) (div_nonneg (hJ i) hp.le)
  have ha' : normalizedTarget 1 g J a = J a / pool 1 J - g := by
    unfold normalizedTarget at *
    exact max_eq_left ((lt_max_iff.mp ha).resolve_right (lt_irrefl _)).le
  have hb' : normalizedTarget 1 g J b = J b / pool 1 J - g := by
    unfold normalizedTarget at *
    exact max_eq_left ((lt_max_iff.mp hb).resolve_right (lt_irrefl _)).le
  have hm : 2 * g ≤ ∑ i, (J i / pool 1 J - normalizedTarget 1 g J i) := by
    calc
      _ = ∑ i ∈ ({a, b} : Finset I), (J i / pool 1 J - normalizedTarget 1 g J i) := by
        simp [hab, ha', hb']
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ ↦ sub_nonneg.mpr (ht i))
  have hs : (∑ i, J i / pool 1 J) < 1 := by
    rw [← Finset.sum_div]
    apply (div_lt_one hp).mpr
    unfold pool
    linarith
  rw [Finset.sum_sub_distrib] at hm
  linarith

theorem alone_pool_lower {A t : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) :
    1 + A ≤ sourcePool 0 A t := by
  have hr : nineRaw (nineCue 0 A) (nineFlow (nineCue 0 A) t) 0 = A := by
    simp [nineRaw, nineCue, source_row 0]
  have hm := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 9))) ↦
    le_max_right (nineRaw (nineCue 0 A) (nineFlow (nineCue 0 A) t) i) 0) (Finset.mem_univ 0)
  change max (nineRaw (nineCue 0 A) (nineFlow (nineCue 0 A) t) 0) 0 ≤ _ at hm
  rw [hr, max_eq_left (by linarith [hA.1] : 0 ≤ A)] at hm
  change 1 + A ≤ 1 + _
  linarith

theorem alone_target_sum {A t : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) (ht : t ∈ Icc (0 : ℝ) H) :
    (∑ i, nineTarget (nineCue 0 A) (nineFlow (nineCue 0 A) t) i) < 22 / 25 := by
  classical
  let J := fun i ↦ max (nineRaw (nineCue 0 A) (nineFlow (nineCue 0 A) t) i) 0
  have h0 := source_target_active 0 hA ht (i := 0) (by decide)
    (by rw [nine_cue_target]; exact hA.1)
  rw [nine_cue_target] at h0
  have hP := source_pool_positive 0 A t
  have hPup := source_pool_upper 0 hA ht
  have ha : 0 < nineTarget (nineCue 0 A) (nineFlow (nineCue 0 A) t) 0 := by
    rw [h0]
    have hh : (3 / 50 : ℝ) < A / sourcePool 0 A t :=
      (lt_div_iff₀ hP).mpr (by nlinarith [hA.1])
    linarith
  by_cases hz : ∀ i : Fin 9, i ≠ 0 → nineTarget (nineCue 0 A) (nineFlow (nineCue 0 A) t) i = 0
  · rw [Finset.sum_eq_single 0 (fun i _ hi ↦ hz i hi) (by simp), h0]
    have hp := alone_pool_lower (t := t) hA
    have hh : A / sourcePool 0 A t < 4 / 5 :=
      (div_lt_iff₀ hP).mpr (by linarith [hA.2])
    linarith
  · push Not at hz
    obtain ⟨i, hi, hne⟩ := hz
    have hb : 0 < nineTarget (nineCue 0 A) (nineFlow (nineCue 0 A) t) i :=
      lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)
    have hh := normalized_sum_two (g := (3 / 50 : ℝ)) (by norm_num) J (fun _ ↦ le_max_right _ _)
      0 i hi.symm ha hb
    convert hh using 1
    · apply Finset.sum_congr rfl
      intro j _
      rfl
    · norm_num

theorem alone_total_bound {A t : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) (ht : t ∈ Icc (0 : ℝ) H) :
    (∑ i, nineFlow (nineCue 0 A) t i) ≤ 22 / 25 := by
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s ↦ ∑ i, nineFlow (nineCue 0 A) s i)
    (f' := fun s ↦ (∑ i, nineTarget (nineCue 0 A) (nineFlow (nineCue 0 A) s) i) -
      (∑ i, nineFlow (nineCue 0 A) s i))
    (a := 0) (b := H) (B := fun _ ↦ (22 / 25 : ℝ)) (B' := fun _ ↦ (0 : ℝ))
    (by have hc := nine_flow_continuous (nineCue 0 A); fun_prop)
    (fun s hs ↦ nine_flow_total_derivative _ hs) (by rw [nine_flow_initial]; norm_num)
    (fun s ↦ hasDerivAt_const s _) _ ht
  intro s hs heq
  have hh := alone_target_sum hA ⟨hs.1, hs.2.le⟩
  linarith

theorem alone_pool_upper {A t : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) (ht : t ∈ Icc (0 : ℝ) H) :
    sourcePool 0 A t ≤ A + 69 / 25 := by
  have hu : (∑ i, nineCue 0 A i) = A := by norm_num [nineCue, Fin.sum_univ_succ]
  have hr (i : Fin 9) : max (nineRaw (nineCue 0 A) (nineFlow (nineCue 0 A) t) i) 0 =
      nineRaw (nineCue 0 A) (nineFlow (nineCue 0 A) t) i :=
    max_eq_left (nine_raw_nonnegative (nine_cue_nonnegative 0 hA)
      (fun j ↦ nine_flow_nonnegative _ _ _) i)
  have hh := nine_raw_sum_bound (nineCue 0 A) (nineFlow (nineCue 0 A) t)
    (fun j ↦ nine_flow_nonnegative _ _ _)
  rw [hu] at hh
  have hm := alone_total_bound hA ht
  change 1 + (∑ i, max (nineRaw (nineCue 0 A) (nineFlow (nineCue 0 A) t) i) 0) ≤ _
  simp_rw [hr]
  linarith

def aloneFence (t : ℝ) : ℝ := (39 / 200) * (1 - Real.exp (-t))

theorem alone_fence_derivative (t : ℝ) :
    HasDerivAt aloneFence ((39 / 200) * Real.exp (-t)) t := by
  have hh := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_neg t).exp).const_mul (39 / 200 : ℝ))
  convert hh using 1
  · rfl
  · ring

theorem alone_source_lower {A t : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) (ht : t ∈ Icc (0 : ℝ) H) :
    aloneFence t ≤ nineFlow (nineCue 0 A) t 0 := by
  suffices hh : -nineFlow (nineCue 0 A) t 0 ≤ -aloneFence t by linarith
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s ↦ -nineFlow (nineCue 0 A) s 0)
    (f' := fun s ↦ -(nineTarget (nineCue 0 A) (nineFlow (nineCue 0 A) s) 0 -
      nineFlow (nineCue 0 A) s 0))
    (a := 0) (b := H) (B := fun s ↦ -aloneFence s)
    (B' := fun s ↦ -((39 / 200) * Real.exp (-s)))
    (by have hc := nine_flow_continuous (nineCue 0 A); fun_prop)
    (fun s hs ↦ (nine_flow_derivative _ _ hs).neg)
    (by norm_num [nine_flow_initial, aloneFence])
    (fun s ↦ (alone_fence_derivative s).neg) _ ht
  intro s hs heq
  have hT := source_target_active 0 hA ⟨hs.1, hs.2.le⟩ (i := 0) (by decide)
    (by rw [nine_cue_target]; exact hA.1)
  rw [nine_cue_target] at hT
  have hp := source_pool_positive 0 A s
  have hup := alone_pool_upper hA ⟨hs.1, hs.2.le⟩
  have htarget : 39 / 200 < nineTarget (nineCue 0 A) (nineFlow (nineCue 0 A) s) 0 := by
    rw [hT]
    have hh : (51 / 200 : ℝ) < A / sourcePool 0 A s :=
      (lt_div_iff₀ hp).mpr (by linarith [hA.1])
    linarith
  unfold aloneFence at heq
  linarith

theorem alone_source_at_201 {A : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100)) :
    194 / 1000 < nineFlow (nineCue 0 A) 201 0 := by
  have hh := alone_source_lower hA (by norm_num [H] : (201 : ℝ) ∈ Icc (0 : ℝ) H)
  have he : Real.exp (-(201 : ℝ)) < 1 / 100000 := by
    have h1 := Real.exp_le_exp.mpr (by norm_num : -(201 : ℝ) ≤ -14)
    linarith [overlap_exp_margin]
  unfold aloneFence at hh
  linarith

end
end MindFormal.A695LearningValue
