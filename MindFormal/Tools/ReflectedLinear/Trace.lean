import MindFormal.Tools.ReflectedLinear.Bounds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The ordinary rate-one D4 filter. These are deterministic scalar
calculus statements; no mind, innovation law or preparation is present. -/
namespace MindFormal.ReflectedLinear
noncomputable section
open Set

/-- Order of two complete rate-one filters on an arbitrary finite interval.
Their entering traces are retained. The forcing may be any continuous path. -/
theorem trace_order {a b : ℝ} (hab : a ≤ b) (r s x y : ℝ → ℝ)
    (hrc : ContinuousOn r (Icc a b)) (hsc : ContinuousOn s (Icc a b))
    (hr : ∀ u ∈ Ioo a b, HasDerivAt r (x u-r u) u)
    (hs : ∀ u ∈ Ioo a b, HasDerivAt s (y u-s u) u)
    (hxy : ∀ u ∈ Ioo a b, x u ≤ y u) (hstart : r a ≤ s a) : r b ≤ s b := by
  let f : ℝ → ℝ := fun u ↦ Real.exp u*(r u-s u)
  have hc : ContinuousOn f (Icc a b) := Real.continuous_exp.continuousOn.mul (hrc.sub hsc)
  have hd (u : ℝ) (hu : u ∈ interior (Icc a b)) :
      HasDerivWithinAt f (Real.exp u*(x u-y u)) (interior (Icc a b)) u := by
    rw [interior_Icc] at hu
    apply HasDerivAt.hasDerivWithinAt
    convert (Real.hasDerivAt_exp u).mul ((hr u hu).sub (hs u hu)) using 1
    simp only [Pi.sub_apply]
    ring
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc hd (by
    intro u hu
    rw [interior_Icc] at hu
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hxy u hu)))
  have hb := hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  have ha : f a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (sub_nonpos.mpr hstart)
  change Real.exp b*(r b-s b) ≤ _ at hb
  nlinarith [Real.exp_pos b]

/-- The exact equal-rate response to c+(x0-c)e^-t. -/
def settlingActivity (c x0 t : ℝ) : ℝ := c+(x0-c)*Real.exp (-t)

def settlingTrace (c x0 r0 t : ℝ) : ℝ :=
  c+(r0-c)*Real.exp (-t)+(x0-c)*t*Real.exp (-t)

theorem settling_trace_zero (c x0 r0 : ℝ) : settlingTrace c x0 r0 0 = r0 := by
  simp [settlingTrace]

theorem settling_trace_derivative (c x0 r0 t : ℝ) :
    HasDerivAt (settlingTrace c x0 r0)
      (settlingActivity c x0 t-settlingTrace c x0 r0 t) t := by
  have he := (hasDerivAt_neg t).exp
  have hd := ((he.const_mul (r0-c)).const_add c).add
    (((hasDerivAt_id t).const_mul (x0-c)).mul he)
  convert hd using 1
  · rfl
  · dsimp [settlingTrace,settlingActivity]
    ring

/-- No stochastic trace row is introduced. An activity error d is filtered
to at most d(1-e^-(b-a)), with the actual entering activity/trace retained. -/
theorem trace_enclosure {a b c x0 d : ℝ} (hab : a ≤ b) (r x : ℝ → ℝ)
    (hrc : ContinuousOn r (Icc a b))
    (hr : ∀ u ∈ Ioo a b, HasDerivAt r (x u-r u) u)
    (hx : ∀ u ∈ Ioo a b,
      |x u-settlingActivity c x0 (u-a)| ≤ d) :
    |r b-settlingTrace c x0 (r a) (b-a)| ≤ d*(1-Real.exp (-(b-a))) := by
  let base := fun u : ℝ ↦ settlingTrace c x0 (r a) (u-a)
  let decay := fun u : ℝ ↦ Real.exp (-(u-a))
  let lower := fun u ↦ base u-d*(1-decay u)
  let upper := fun u ↦ base u+d*(1-decay u)
  let forcing := fun u : ℝ ↦ settlingActivity c x0 (u-a)
  have hbase (u : ℝ) : HasDerivAt base (forcing u-base u) u := by
    simpa only [mul_one,base,forcing,Function.comp_def,id_eq] using (settling_trace_derivative c x0 (r a) (u-a)).comp u
      ((hasDerivAt_id u).sub_const a)
  have hdecay (u : ℝ) : HasDerivAt decay (-decay u) u := by
    convert (((hasDerivAt_id u).sub_const a).neg).exp using 1 <;>
      simp [decay]
  have hcorrection (u : ℝ) : HasDerivAt (fun u ↦ d*(1-decay u)) (d*decay u) u := by
    convert ((hdecay u).const_sub 1).const_mul d using 1; ring
  have hl (u : ℝ) : HasDerivAt lower (forcing u-d-lower u) u := by
    convert (hbase u).sub (hcorrection u) using 1
    dsimp [lower]
    ring
  have hu (u : ℝ) : HasDerivAt upper (forcing u+d-upper u) u := by
    convert (hbase u).add (hcorrection u) using 1
    dsimp [upper]
    ring
  have hlow := trace_order hab lower r (fun u ↦ forcing u-d) x
    (continuous_iff_continuousAt.mpr (fun u ↦ (hl u).continuousAt)).continuousOn hrc
    (fun u _ ↦ hl u) hr (fun u hu ↦ by
      have hh := (abs_le.mp (hx u hu)).1
      change forcing u-d ≤ x u
      linarith) (by simp [lower,base,decay,settling_trace_zero])
  have hupp := trace_order hab r upper x (fun u ↦ forcing u+d) hrc
    (continuous_iff_continuousAt.mpr (fun u ↦ (hu u).continuousAt)).continuousOn
    hr (fun u _ ↦ hu u) (fun u hu ↦ by
      have hh := (abs_le.mp (hx u hu)).2
      change x u ≤ forcing u+d
      linarith) (by simp [upper,base,decay,settling_trace_zero])
  change base b-d*(1-decay b) ≤ r b at hlow
  change r b ≤ base b+d*(1-decay b) at hupp
  apply abs_le.mpr
  constructor <;> linarith

end
end MindFormal.ReflectedLinear
