import MindFormal.Example.A695LearningValue.MeanValueEquation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.NativeMean
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A pathwise activity envelope for the actual minimal floor. -/
theorem activity_envelope (G : PhysicalGlobalData 4 2 Unit Unit)
    (H : ℝ≥0) {w : ℝ} (hw : 0 ≤ w)
    (hs : ∀ i, x G i 0 ≤ 1)
    (hnoise : ∀ t : ℝ≥0,t ≤ H → ∀ c,|G.driver t c| ≤ w)
    (i : Fin 4) (t : HorizonTime (H : ℝ)) : |x G i t| ≤ 1+4*w := by
  let D := G.toFinite H
  let X := pathCoordinate (D.response D.coupledHistory) (.inr (.inl i))
  let W := pathCoordinate D.driver (.inr (.inl i))
  have he := ReflectedLinear.upper_envelope H.coe_nonneg D.data.activity.ν_pos.le X W _
    (D.scalarTarget D.coupledHistory i) (physical_scalar_dynamics D D.coupledHistory i)
    (fun s ↦ congrArg (fun z ↦ D.data.activity.ν*(D.scalarTarget D.coupledHistory i s-z))
      (Set.IccExtend_val H.coe_nonneg X s)) hw zero_le_one t
    (fun s _ ↦ by
      have ht := (assembledTarget_bounds D.data (D.coupledInput s) (D.coupledMode s)
        ((D.response D.coupledHistory).IccExtend H.coe_nonneg s) i).2
      change D.scalarTarget D.coupledHistory i s < 1-D.data.activity.g at ht
      linarith [D.data.activity.g_pos])
    (fun s _ ↦ by
      change |pathCoordinate (G.toFinite H).driver (.inr (.inl i)) s-
        pathCoordinate (G.toFinite H).driver (.inr (.inl i)) ⟨0,le_rfl,H.coe_nonneg⟩| ≤ w
      rw [G.window_driver,G.window_driver,Real.toNNReal_zero,G.driver_zero]
      simp only [Pi.zero_apply,sub_zero]
      exact hnoise s.val.toNNReal (Real.toNNReal_le_iff_le_coe.mpr s.property.2) _)
  have hstart : X ⟨0,le_rfl,H.coe_nonneg⟩ ≤ 1 := by
    rw [G.window_activity]
    exact hs i
  have hmax : max (X ⟨0,le_rfl,H.coe_nonneg⟩) 1 ≤ 1 := max_le hstart le_rfl
  have hnonneg : 0 ≤ x G i t := (G.realPath t).property.1 i
  rw [abs_of_nonneg hnonneg]
  have hh : X t ≤ 1+4*w := he.trans (by linarith)
  change mindActivity (G.state t) i ≤ _
  rw [← G.window_activity H i t]
  exact hh

/-- D4 keeps traces below the entering trace plus the native activity
ceiling times the elapsed interval. No trace is externally held. -/
theorem base_envelope (G : PhysicalGlobalData 4 2 Unit Unit) (hd : G.data = drift)
    (H : ℝ≥0) (hH : (H : ℝ) ≤ 1) {w : ℝ} (hw : 0 ≤ w)
    (hsx : ∀ i, x G i 0 ≤ 1) (hsr : ∀ i, r G i 0 ≤ 1)
    (hnoise : ∀ t : ℝ≥0,t ≤ H → ∀ c,|G.driver t c| ≤ w)
    (i : Fin 4) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    |x G i t| ≤ 4*(1+w) ∧ |r G i t| ≤ 4*(1+w) := by
  have hx (s : ℝ) (hs : s ∈ Icc 0 (H : ℝ)) : |x G i s| ≤ 1+4*w :=
    activity_envelope G H hw hsx hnoise i ⟨s,hs⟩
  refine ⟨(hx t ht).trans (by linarith),?_⟩
  have hr := (physical_trace_window G i () (a:=0) le_rfl ht.1 (by
    intro s hs
    exact (le_abs_self _).trans (hx s ⟨hs.1,hs.2.trans ht.2⟩))).2
  rw [hd,drift_rate,one_mul,sub_zero] at hr
  have ht1 : t ≤ 1 := ht.2.trans hH
  have hprod : (1+4*w)*t ≤ 1+4*w :=
    mul_le_of_le_one_right (by positivity) ht1
  have hr0 : 0 ≤ r G i t := (G.realPath t).property.2 i ()
  rw [abs_of_nonneg hr0]
  change r G i t ≤ r G i 0+(1+4*w)*t at hr
  linarith [hsr i]

theorem delta_envelope (G : PhysicalGlobalData 4 2 Unit Unit) {A : ℝ} (hA : 0 ≤ A)
    (t : ℝ) (hx : ∀ i, |x G i t| ≤ A) (hr : ∀ i, |r G i t| ≤ A) (b : Fin 2) :
    |delta G b t| ≤ 1+12*A*‖fun p : Fin 4 × Fin 2 ↦ v G p.1 p.2 t‖ := by
  let V := ‖fun p : Fin 4 × Fin 2 ↦ v G p.1 p.2 t‖
  have hv (j : Fin 4) : |v G j b t| ≤ V := by
    simpa only [Real.norm_eq_abs,V] using
      norm_le_pi_norm (fun p : Fin 4 × Fin 2 ↦ v G p.1 p.2 t) (j,b)
  have ha (j : Fin 4) : |x G j t-2*r G j t| ≤ 3*A := by
    have h2 : |2*r G j t| ≤ 2*A := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hr j) (by norm_num)
    have he := (abs_sub (x G j t) (2*r G j t)).trans (add_le_add (hx j) h2)
    linarith
  calc
    _ ≤ |(1/10 : ℝ)|+∑ j,|(x G j t-2*r G j t)*v G j b t| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ 1+∑ _j : Fin 4,(3*A)*V := by
      apply add_le_add (by norm_num)
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (ha j) (hv j) (abs_nonneg _) (by positivity)
    _ = _ := by simp [V]; ring

theorem value_drift_envelope (G : PhysicalGlobalData 4 2 Unit Unit) {A : ℝ} (hA : 1 ≤ A)
    (t : ℝ) (hx : ∀ i, |x G i t| ≤ A) (hr : ∀ i, |r G i t| ≤ A)
    (i : Fin 4) (b : Fin 2) :
    |valueDrift G i b t| ≤ 32*A^2+
      (32*A^2)*‖fun p : Fin 4 × Fin 2 ↦ v G p.1 p.2 t‖ := by
  have hA0 : 0 ≤ A := by linarith
  have heta : |drift.η b| ≤ 2 := by rw [drift_eta]; split_ifs <;> norm_num
  have hηr : |drift.η b*r G i t| ≤ 2*A := by
    rw [abs_mul];exact mul_le_mul heta (hr i) (abs_nonneg _) (by norm_num)
  have he := mul_le_mul hηr (delta_envelope G hA0 t hx hr b)
    (abs_nonneg _) (by positivity : 0 ≤ 2*A)
  have hV := norm_nonneg (fun p : Fin 4 × Fin 2 ↦ v G p.1 p.2 t)
  have hA2 : A ≤ A^2 := by nlinarith
  unfold valueDrift
  rw [abs_mul]
  nlinarith [mul_nonneg (sq_nonneg A) hV]

/-- The complete III bank has an explicit exponential envelope driven by
the original additive path. No writer is replaced by this bound. -/
theorem value_envelope (G : PhysicalGlobalData 4 2 Unit Unit) (hd : G.data = drift)
    (hprimary : ∀ t b, G.data.reward (G.input t) b = 1 / 10)
    (H : ℝ≥0) (hH : (H : ℝ) ≤ 1) {w : ℝ} (hw : 0 ≤ w)
    (hsx : ∀ i, x G i 0 ≤ 1) (hsr : ∀ i, r G i 0 ≤ 1)
    (hsv : ∀ i b, v G i b 0 = 0)
    (hnoise : ∀ t : ℝ≥0,t ≤ H → ∀ c,|G.driver t c| ≤ w)
    (i : Fin 4) (b : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    |v G i b t| ≤ (1+w)*Real.exp (512*(1+w)^2*t) := by
  let A := 4*(1+w)
  let C := 32*A^2
  let rows := fun p : Fin 4 × Fin 2 ↦
    (Sum.inr (Sum.inr (Sum.inl (p.1,p.2,()))) : Coord)
  have hA : 1 ≤ A := by dsimp [A];linarith
  have hC : 0 < C := by dsimp [C];positivity
  have he := G.nonfloor_linear_from rows (fun _ ↦ rfl) le_rfl ht.1
    (W:=0) (b:=w) (F:=C) (c:=C) le_rfl hw hC.le hC
    (fun p ↦ by simp only [rows];rw [show G.state 0 _=v G p.1 p.2 0 from rfl,hsv];norm_num)
    (fun s hs p ↦ by
      rw [Real.toNNReal_zero,G.driver_zero]
      simp only [Pi.zero_apply,sub_zero]
      exact hnoise s.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2)) _)
    (fun s hs p ↦ by
      rw [valueDrift_original G hd hprimary]
      exact value_drift_envelope G hA s
        (fun j ↦ (base_envelope G hd H hH hw hsx hsr hnoise j s
          ⟨hs.1.le,hs.2.trans ht.2⟩).1)
        (fun j ↦ (base_envelope G hd H hH hw hsx hsr hnoise j s
          ⟨hs.1.le,hs.2.trans ht.2⟩).2) p.1 p.2) (i,b)
  change |v G i b t| ≤ _ at he
  have hfrac : C*(Real.exp (C*(t-0))-1)/C=Real.exp (C*t)-1 := by
    rw [sub_zero,mul_div_cancel_left₀ _ hC.ne']
  rw [zero_add,hfrac,sub_zero] at he
  dsimp only [C,A] at he
  have hmul : 32*(4*(1+w))^2=512*(1+w)^2 := by ring
  rw [hmul] at he
  linarith

end
end MindFormal.A695LearningValue.NativeMean
