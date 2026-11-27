import MindFormal.Tools.ScalarComparison
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory

/-- OC1.14's scalar tube. The comparison uses the actual floor regulator,
the full target error and the residual after cancelling the common forcing.
The interior reference permits both shifted comparison paths. -/
theorem reflected_reference_tube {H ν T₀ d₀ dT b : ℝ} (hH : 0 ≤ H)
    (hν : 0 ≤ ν) (hd₀ : 0 ≤ d₀) (hdT : 0 ≤ dT) (hb : 0 ≤ b)
    (x y w v : C(HorizonTime H, ℝ)) (target : ℝ → ℝ)
    (hx : ScalarDynamics hH x w (fun t ↦ ν*(target t-x.IccExtend hH t)))
    (hyint : IntervalIntegrable (fun t ↦ ν*(T₀-y.IccExtend hH t)) volume 0 H)
    (hyeq : ∀ t, y t = y ⟨0,le_rfl,hH⟩+
      (∫ s in (0:ℝ)..(t:ℝ), ν*(T₀-y.IccExtend hH s))+(v t-v ⟨0,le_rfl,hH⟩))
    (hinterior : ∀ t, d₀+dT ≤ y t)
    (hstart : |x ⟨0,le_rfl,hH⟩-y ⟨0,le_rfl,hH⟩| ≤ d₀)
    (hdriver : ∀ t, |(w t-w ⟨0,le_rfl,hH⟩)-(v t-v ⟨0,le_rfl,hH⟩)| ≤ b)
    (htarget : ∀ t : HorizonTime H, |target t-T₀| ≤ dT) (t : HorizonTime H) :
    |x t-y t| ≤ d₀+dT+2*b := by
  let e := d₀+dT
  let upper : C(HorizonTime H,ℝ) := y+ContinuousMap.const _ e
  let lower : C(HorizonTime H,ℝ) := y-ContinuousMap.const _ e
  have he : 0 ≤ e := add_nonneg hd₀ hdT
  have hu : ∀ s, 0 ≤ upper s := fun s ↦ by
    change 0 ≤ y s+e
    linarith [hinterior s]
  have hl : ∀ s, 0 ≤ lower s := fun s ↦ sub_nonneg.mpr (hinterior s)
  have upper_eq : ∃ k : C(HorizonTime H,ℝ), Monotone k ∧ ∀ s,
      upper s = upper ⟨0,le_rfl,hH⟩+(∫ r in (0:ℝ)..(s:ℝ), ν*(T₀-y.IccExtend hH r))+
        (v s-v ⟨0,le_rfl,hH⟩)+k s := by
    refine ⟨0,fun _ _ _ ↦ le_rfl,fun s ↦ ?_⟩
    change y s+e = (y ⟨0,le_rfl,hH⟩+e)+_+_+0
    rw [hyeq s]
    ring
  have lower_dyn : ScalarDynamics hH lower v (fun r ↦ ν*(T₀-y.IccExtend hH r)) := by
    refine ⟨hyint,⟨0,rfl,fun _ _ _ ↦ le_rfl,fun _ _ _ _ ↦ rfl,fun s ↦ ?_⟩,hl⟩
    change y s-e = (y ⟨0,le_rfl,hH⟩-e)+_+_+0
    rw [hyeq s]
    ring
  have habs := abs_le.mp hstart
  have hupper := scalar_dissipative_upper_comparison hH x upper w v
    (fun r ↦ ν*(target r-x.IccExtend hH r)) (fun r ↦ ν*(T₀-y.IccExtend hH r))
    hx hyint hu upper_eq t hb (by change _-(_+e) ≤ b; dsimp [e]; linarith)
    (fun s _ ↦ hdriver s) (fun s _ hs ↦ ?_)
  · have hlower := scalar_dissipative_upper_comparison hH lower x v w
      (fun r ↦ ν*(T₀-y.IccExtend hH r)) (fun r ↦ ν*(target r-x.IccExtend hH r))
      lower_dyn hx.integrable hx.nonnegative
      (by obtain ⟨k,_,hm,_,heq⟩ := hx.regulator; exact ⟨k,hm,heq⟩) t hb
      (by change (_-e)-_ ≤ b; dsimp [e]; linarith)
      (fun s _ ↦ by simpa only [abs_sub_comm] using hdriver s) (fun s _ hs ↦ ?_)
    · change x t-(y t+e) ≤ 2*b at hupper
      change (y t-e)-x t ≤ 2*b at hlower
      rw [abs_le]
      constructor <;> dsimp [e] at * <;> linarith
    · change ν*(T₀-Set.IccExtend hH y s) ≤ ν*(target s-Set.IccExtend hH x s)
      rw [Set.IccExtend_val,Set.IccExtend_val]
      apply mul_le_mul_of_nonneg_left _ hν
      have hh := (abs_le.mp (htarget s)).1
      change x s ≤ y s-e at hs
      dsimp [e] at hs
      linarith
  · change ν*(target s-Set.IccExtend hH x s) ≤ ν*(T₀-Set.IccExtend hH y s)
    rw [Set.IccExtend_val,Set.IccExtend_val]
    apply mul_le_mul_of_nonneg_left _ hν
    have hh := (abs_le.mp (htarget s)).2
    change y s+e ≤ x s at hs
    dsimp [e] at hs
    linarith

/-- Reconstruction from a conserved total gives positive reference activities
through the outer absorbing boundary, with the complete OC1.14 margin. -/
theorem reconstructed_interior {S L e z : ℝ}
    (hmargin : L+4*e < S) (hz : |z| ≤ L+2*e) :
    e < (S+z)/2 ∧ e < (S-z)/2 := by
  have hh := abs_le.mp hz
  constructor <;> linarith

/-- At a common activity bar the lead is determined by the total. -/
theorem answer_lead_error {a S e x y : ℝ} (hw : x=a) (hr : y ≤ a)
    (htotal : |x+y-S| ≤ 2*e) :
    |(x-y)-(2*a-S)| ≤ 2*e ∧ |x-y|=x-y := by
  constructor
  · have he : (x-y)-(2*a-S) = -(x+y-S) := by rw [hw]; ring
    rw [he,abs_neg]
    exact htotal
  · exact abs_of_nonneg (by rw [hw]; linarith)

end
end MindFormal.ScalarExit
