import MindFormal.Example.Overlap.CopyFlow
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The strict total-target bound and the resulting global activity wall
for the constructed nine-variable comparison, rather than an invariant
region supplied as a preparation premise. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators

/-- The gate is paid by at least one active coordinate. If no coordinate
is active, the whole target sum is zero. -/
theorem normalized_sum_lt {I : Type*} [Fintype I] {g : ℝ}
    (hg : 0 ≤ g) (hg1 : g < 1) (J : I → ℝ) (hJ : ∀ i, 0 ≤ J i) :
    (∑ i, normalizedTarget 1 g J i) < 1-g := by
  have hp : 0 < pool 1 J := pool_pos 1 J (by norm_num) hJ
  have ht0 (i : I) : 0 ≤ normalizedTarget 1 g J i := le_max_right _ _
  have htle (i : I) : normalizedTarget 1 g J i ≤ J i/pool 1 J :=
    max_le (sub_le_self _ hg) (div_nonneg (hJ i) hp.le)
  by_cases hz : ∀ i, normalizedTarget 1 g J i = 0
  · simp only [Finset.sum_eq_zero (fun i _ ↦ hz i)]
    linarith
  · push Not at hz
    obtain ⟨i,hi⟩ := hz
    have hi0 : 0 < normalizedTarget 1 g J i := lt_of_le_of_ne (ht0 i) (Ne.symm hi)
    have hi' : normalizedTarget 1 g J i = J i/pool 1 J-g := by
      unfold normalizedTarget at *
      exact max_eq_left ((lt_max_iff.mp hi0).resolve_right (lt_irrefl _)).le
    have hl : g ≤ ∑ j, (J j/pool 1 J-normalizedTarget 1 g J j) := by
      calc
        _ = J i/pool 1 J-normalizedTarget 1 g J i := by rw [hi']; ring
        _ ≤ _ := Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (htle j)) (Finset.mem_univ i)
    have hs : (∑ j, J j/pool 1 J) < 1 := by
      rw [← Finset.sum_div]
      apply (div_lt_one hp).mpr
      unfold pool
      linarith
    rw [Finset.sum_sub_distrib] at hl
    linarith

theorem nine_target_sum_lt (u x : Fin 9 → ℝ) :
    (∑ i, nineTarget u x i) < 47/50 := by
  simpa only [nineTarget,show (1 : ℝ)-3/50 = 47/50 by norm_num] using
    normalized_sum_lt (g := (3/50 : ℝ)) (by norm_num) (by norm_num)
      (fun j ↦ max (nineRaw u x j) 0) (fun _ ↦ le_max_right _ _)

theorem nine_flow_total_derivative (u : Fin 9 → ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) :
    HasDerivWithinAt (fun s ↦ ∑ i, nineFlow u s i)
      ((∑ i, nineTarget u (nineFlow u t) i)-(∑ i, nineFlow u t i)) (Ici t) t := by
  simpa only [Finset.sum_sub_distrib] using
    HasDerivWithinAt.fun_sum (fun i (_hi : i ∈ (Finset.univ : Finset (Fin 9))) ↦
      nine_flow_derivative u i ht)

theorem nine_flow_total_bound (u : Fin 9 → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    (∑ i, nineFlow u t i) ≤ 47/50 := by
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s ↦ ∑ i, nineFlow u s i)
    (f' := fun s ↦ (∑ i, nineTarget u (nineFlow u s) i)-(∑ i, nineFlow u s i))
    (a := 0) (b := H) (B := fun _ ↦ (47/50 : ℝ)) (B' := fun _ ↦ (0 : ℝ))
    (by have hc := nine_flow_continuous u; fun_prop)
    (fun s hs ↦ nine_flow_total_derivative u hs)
    (by rw [nine_flow_initial]; norm_num)
    (fun s ↦ hasDerivAt_const s _) _ ht
  intro s _ hs
  have hh := nine_target_sum_lt u (nineFlow u s)
  rw [hs]
  linarith

/-- A completely absent source row stays zero in the constructed flow;
this is derived from the ODE and blank start. -/
theorem nine_flow_zero_row (u : Fin 9 → ℝ) (i : Fin 9) (hui : u i = 0)
    (hrow : ∀ j, nineWeight i j = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    nineFlow u t i = 0 := by
  have htarget (s : ℝ) : nineTarget u (nineFlow u s) i = 0 := by
    have hr : nineRaw u (nineFlow u s) i = 0 := by simp [nineRaw,hui,hrow]
    norm_num [nineTarget,normalizedTarget,hr]
  have hd (s : ℝ) (hs : s ∈ Ico (0 : ℝ) H) :
      HasDerivWithinAt (fun s ↦ nineFlow u s i) (-nineFlow u s i) (Ici s) s := by
    simpa only [htarget,zero_sub] using nine_flow_derivative u i hs
  have hh := image_le_of_deriv_right_le_deriv_boundary
    (f := fun s ↦ nineFlow u s i) (f' := fun s ↦ -nineFlow u s i)
    (a := 0) (b := H) (B := fun _ ↦ (0 : ℝ)) (B' := fun _ ↦ (0 : ℝ))
    (by have hc := nine_flow_continuous u; fun_prop) hd
    (by rw [nine_flow_initial]; rfl) continuousOn_const
    (fun s _ ↦ (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt)
    (fun s _ ↦ neg_nonpos.mpr (nine_flow_nonnegative u s i)) ht
  exact le_antisymm hh (nine_flow_nonnegative u t i)

end
end MindFormal.OverlapSource
