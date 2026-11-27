import MindFormal.Example.Overlap.SourcePool
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Both source gates and the S=421/1000 wall are proved while all private
associate coordinates are still included in the pool. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators

theorem source_row : ∀ i j : Fin 9, i.val < 4 → nineWeight i j = 0 := by decide +kernel

theorem nine_source_raw (d : Fin 4) (A : ℝ) (x : Fin 9 → ℝ) {i : Fin 9} (hi : i.val < 4) :
    nineRaw (nineCue d A) x i = nineCue d A i := by
  simp [nineRaw,fun j ↦ source_row i j hi]

theorem nine_cue_target (d : Fin 4) (A : ℝ) : nineCue d A 0 = A := by simp [nineCue]

theorem nine_cue_competitor (d : Fin 4) (hd : 0 < d.val) (A : ℝ) :
    nineCue d A (d.castLE (by decide : 4 ≤ 9)) = 11/10 := by
  fin_cases d <;> norm_num [nineCue] at *

theorem source_target_active (d : Fin 4) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H)
    {i : Fin 9} (hi : i.val < 4) (hu : 19/20 ≤ nineCue d A i) :
    nineTarget (nineCue d A) (nineFlow (nineCue d A) t) i =
      nineCue d A i/sourcePool d A t-3/50 := by
  have hp := source_pool_positive d A t
  have hb := source_pool_upper d hA ht
  have hgate : 0 < nineCue d A i/sourcePool d A t-3/50 := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ hp).mpr
    nlinarith
  unfold nineTarget normalizedTarget
  dsimp only
  rw [nine_source_raw d A _ hi,max_eq_left (by linarith : 0 ≤ nineCue d A i)]
  exact max_eq_left hgate.le

def sourceS (d : Fin 4) (A t : ℝ) : ℝ :=
  nineFlow (nineCue d A) t 0+nineFlow (nineCue d A) t (d.castLE (by decide : 4 ≤ 9))

theorem source_s_derivative (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Ico (0 : ℝ) H) :
    HasDerivWithinAt (sourceS d A)
      ((A+11/10)/sourcePool d A t-3/25-sourceS d A t) (Ici t) t := by
  have hT := nine_flow_derivative (nineCue d A) 0 ht
  have hD := nine_flow_derivative (nineCue d A) (d.castLE (by decide : 4 ≤ 9)) ht
  have hT' := source_target_active d hA ⟨ht.1,ht.2.le⟩ (i := 0) (by decide)
    (by rw [nine_cue_target]; exact hA.1)
  have hD' := source_target_active d hA ⟨ht.1,ht.2.le⟩
    (i := d.castLE (by decide : 4 ≤ 9)) d.isLt (by rw [nine_cue_competitor d hd]; norm_num)
  rw [hT',nine_cue_target] at hT
  rw [hD',nine_cue_competitor d hd] at hD
  convert hT.add hD using 1
  · rfl
  · dsimp [sourceS]
    ring

theorem pool_ge_source_s (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) :
    1+A+11/10+2*sourceS d A t ≤ sourcePool d A t := by
  let x := nineFlow (nineCue d A) t
  have hx (i : Fin 9) : 0 ≤ x i := nine_flow_nonnegative _ _ _
  have hr (i : Fin 9) : max (nineRaw (nineCue d A) x i) 0 = nineRaw (nineCue d A) x i :=
    max_eq_left (nine_raw_nonnegative (nine_cue_nonnegative d hA) hx i)
  change 1+A+11/10+2*(x 0+x (d.castLE (by decide : 4 ≤ 9))) ≤
    1+(∑ i, max (nineRaw (nineCue d A) x i) 0)
  simp_rw [hr]
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  have h5 := hx 5
  have h6 := hx 6
  have h7 := hx 7
  fin_cases d <;> norm_num [nineRaw,nineCue,nineWeight,Fin.sum_univ_succ] at * <;> linarith

theorem source_s_bound (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    sourceS d A t ≤ 421/1000 := by
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f := sourceS d A)
    (f' := fun s ↦ (A+11/10)/sourcePool d A s-3/25-sourceS d A s)
    (a := 0) (b := H) (B := fun _ ↦ (421/1000 : ℝ)) (B' := fun _ ↦ (0 : ℝ))
    (by unfold sourceS; have hc := nine_flow_continuous (nineCue d A); fun_prop)
    (fun s hs ↦ source_s_derivative d hd hA hs)
    (by norm_num [sourceS,nine_flow_initial])
    (fun s ↦ hasDerivAt_const s _) _ ht
  intro s _ hs
  have hp := source_pool_positive d A s
  have hb := pool_ge_source_s d hd hA (t := s)
  rw [hs] at hb ⊢
  have hh : (A+11/10)/sourcePool d A s < 3/25+421/1000 := by
    apply (div_lt_iff₀ hp).mpr
    nlinarith [hA.2]
  linarith

end
end MindFormal.OverlapSource
