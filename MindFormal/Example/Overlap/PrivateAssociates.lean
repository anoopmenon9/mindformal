import MindFormal.Example.Overlap.SourceShares
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Private associates are proved inactive in the constructed full-pool
comparison. The signed source margin is uniform before this conclusion. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set

def nineAssociate (h : Fin 4) : Fin 9 := ⟨4+h.val,by have := h.isLt; omega⟩
def privateAssociate (d h : Fin 4) : Prop :=
  ¬(nineWeight (nineAssociate h) 0 = 1 ∧
    nineWeight (nineAssociate h) (d.castLE (by decide : 4 ≤ 9)) = 1)

theorem absent_source_zero (d : Fin 4) (A : ℝ) {i : Fin 9} (hi : i.val < 4)
    (hi0 : i ≠ 0) (hid : i ≠ d.castLE (by decide : 4 ≤ 9)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    nineFlow (nineCue d A) t i = 0 := by
  apply nine_flow_zero_row (nineCue d A) i (by simp [nineCue,hi0,hid])
    (fun j ↦ source_row i j hi) ht

theorem private_raw_bound (d h : Fin 4) (hd : 0 < d.val) (hh : privateAssociate d h)
    (A : ℝ) (x : Fin 9 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h1 : d ≠ 1 → x 1 = 0) (h2 : d ≠ 2 → x 2 = 0) (h3 : d ≠ 3 → x 3 = 0) :
    nineRaw (nineCue d A) x (nineAssociate h) ≤
      max (x 0) (x (d.castLE (by decide : 4 ≤ 9)))+2*x (nineAssociate h) := by
  have hL := le_max_left (x 0) (x (d.castLE (by decide : 4 ≤ 9)))
  have hR := le_max_right (x 0) (x (d.castLE (by decide : 4 ≤ 9)))
  have hM : 0 ≤ max (x 0) (x (d.castLE (by decide : 4 ≤ 9))) := (hx 0).trans hL
  fin_cases d <;> fin_cases h <;>
    norm_num [privateAssociate,nineAssociate,nineRaw,nineCue,nineWeight,Fin.sum_univ_succ] at *
  all_goals simp_all [le_max_iff]

theorem private_target_le_activity (d h : Fin 4) (hd : 0 < d.val) (hh : privateAssociate d h)
    {A t : ℝ} (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    nineTarget (nineCue d A) (nineFlow (nineCue d A) t) (nineAssociate h) ≤
      nineFlow (nineCue d A) t (nineAssociate h) := by
  let x := nineFlow (nineCue d A) t
  have hx (i : Fin 9) : 0 ≤ x i := nine_flow_nonnegative _ _ _
  have h1 : d ≠ 1 → x 1 = 0 := by
    intro hn
    apply absent_source_zero d A (by decide) (by decide) _ ht
    intro he
    apply hn
    apply Fin.ext
    exact (congrArg Fin.val he).symm
  have h2 : d ≠ 2 → x 2 = 0 := by
    intro hn
    apply absent_source_zero d A (by decide) (by decide) _ ht
    intro he
    apply hn
    apply Fin.ext
    exact (congrArg Fin.val he).symm
  have h3 : d ≠ 3 → x 3 = 0 := by
    intro hn
    apply absent_source_zero d A (by decide) (by decide) _ ht
    intro he
    apply hn
    apply Fin.ext
    exact (congrArg Fin.val he).symm
  have hr := private_raw_bound d h hd hh A x hx h1 h2 h3
  have hg := private_feedforward_gap d hd hA ht
  have hM : max (x 0) (x (d.castLE (by decide : 4 ≤ 9))) < (3/50)*sourcePool d A t :=
    max_lt (by linarith [hg.1]) (by linarith [hg.2])
  have hp := source_pool_positive d A t
  have hP := source_pool_lower d hd hA (t := t)
  have hx' := hx (nineAssociate h)
  have hr0 := nine_raw_nonnegative (nine_cue_nonnegative d hA) hx (nineAssociate h)
  change max (max (nineRaw (nineCue d A) x (nineAssociate h)) 0/sourcePool d A t-3/50) 0 ≤ x (nineAssociate h)
  rw [max_eq_left hr0]
  apply max_le _ hx'
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ hp).mpr
  have hhP : 0 ≤ sourcePool d A t-2 := by linarith [hA.1]
  nlinarith [mul_nonneg hhP hx']

/-- This is a conclusion about the constructed flow, with no private-
inactivity or finite-time response certificate among its assumptions. -/
theorem private_associate_inactive (d h : Fin 4) (hd : 0 < d.val) (hh : privateAssociate d h)
    {A t : ℝ} (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    nineFlow (nineCue d A) t (nineAssociate h) = 0 := by
  let u := nineCue d A
  let j := nineAssociate h
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (f := fun s ↦ nineFlow u s j)
    (f' := fun s ↦ nineTarget u (nineFlow u s) j-nineFlow u s j)
    (a := 0) (b := H) (B := fun _ ↦ (0 : ℝ)) (B' := fun _ ↦ (0 : ℝ))
    (by have hc := nine_flow_continuous u; fun_prop)
    (fun s hs ↦ nine_flow_derivative u j hs)
    (by rw [nine_flow_initial]; rfl) continuousOn_const
    (fun s _ ↦ (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt)
    (fun s hs ↦ sub_nonpos.mpr (private_target_le_activity d h hd hh hA ⟨hs.1,hs.2.le⟩)) ht
  exact le_antisymm hle (nine_flow_nonnegative u t j)

end
end MindFormal.OverlapSource
