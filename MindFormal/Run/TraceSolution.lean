import MindFormal.Run.AssembledNonexplosion
set_option linter.style.header false

/-!
02.12: D4 is an unreflected ordinary trace equation along the constructed
constant-additive-driver solution. A zero trace innovation is essential.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- 02.12: constant-amplitude D4 integral identity. For finite indices,
H>=0, any assembled coefficient data and input/mode, continuous state/driver,
integrable assembled forcing and the ordinary-floor reflected equation,
if every trace driver coordinate is zero then each trace equals its initial
trace plus the integral of lambda*(activity-trace). No trace push or trace
noise is introduced; no regularity of the input in time is required here. -/
theorem assembledSolution_trace_integral {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) {H : ℝ} (hH : 0 ≤ H) (u q : ℝ → C → ℝ)
    (start : MindState C n T Λ) (w x : C(HorizonTime H, MindState C n T Λ))
    (hi : IntervalIntegrable
      (fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)) volume 0 H)
    (hx : reflectedForcing hH mindFloor _ hi start w = x)
    (hw : ∀ t i l, mindTrace (w t) i l = 0) (i : C) (l : Λ) (t : HorizonTime H) :
    mindTrace (x t) i l = mindTrace start i l +
      ∫ s in (0 : ℝ)..(t : ℝ), d.rate l *
        (mindActivity (x.IccExtend hH s) i - mindTrace (x.IccExtend hH s) i l) := by
  let f := fun s ↦ assembledDrift d (u s) (q s) (x.IccExtend hH s)
  have hi' : IntervalIntegrable f volume 0 t := hi.mono_set (by
    rw [uIcc_of_le t.property.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2)
  have hc := (ContinuousLinearMap.proj (.inr (.inr (.inr (i,l)))) :
    MindState C n T Λ →L[ℝ] ℝ).intervalIntegral_comp_comm hi'
  change (∫ s in (0 : ℝ)..(t : ℝ), f s (.inr (.inr (.inr (i,l))))) =
    (∫ s in (0 : ℝ)..(t : ℝ), f s) (.inr (.inr (.inr (i,l)))) at hc
  have he := (productReflection_coordinates mindFloor
    (forcingInput hH f hi start w) t (.inr (.inr (.inr (i,l))))).2 rfl
  change reflectedForcing hH mindFloor f hi start w t (.inr (.inr (.inr (i,l)))) = _ at he
  rw [hx] at he
  change mindTrace (x t) i l = mindTrace start i l +
    (∫ s in (0 : ℝ)..(t : ℝ), f s) (.inr (.inr (.inr (i,l)))) + mindTrace (w t) i l at he
  rw [hw,add_zero,← hc] at he
  exact he

/-- 02.12: a constant-amplitude, noise-free D4 coordinate has its actual
within-interval derivative. For H>=0, continuous scalar activity/trace paths,
real rate and initial value, the integral equation on [0,H] implies
r'=rate*(a-r) there. The derivative is one-sided at interval endpoints;
no derivative of a noisy activity is required. -/
theorem trace_integral_derivative {H rate start : ℝ} (a r : ℝ → ℝ)
    (ha : Continuous a) (hr : Continuous r)
    (he : ∀ t ∈ Icc 0 H, r t = start + ∫ s in (0 : ℝ)..t, rate * (a s - r s))
    (t : ℝ) (ht : t ∈ Icc 0 H) :
    HasDerivWithinAt r (rate * (a t - r t)) (Icc 0 H) t := by
  have hc : Continuous (fun s ↦ rate * (a s - r s)) := continuous_const.mul (ha.sub hr)
  have hd := ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add start)
    |>.hasDerivWithinAt (s := Icc 0 H)
  exact hd.congr_of_mem he ht

/-- 02.12: unreflected D4 preserves the nonnegative domain. For H>=0,
nonnegative rate/start, continuous activity and trace on the real line,
nonnegative activity on [0,H], and the D4 integral equation there, the trace
at H is nonnegative. An integrating factor and the fundamental theorem of
calculus prove this without assuming trace invariance or adding reflection.
This deterministic lemma applies to constant additive noise with zero trace
loading, even though the activity path need not be differentiable. -/
theorem trace_integral_nonnegative {H rate start : ℝ} (hH : 0 ≤ H)
    (hrate : 0 ≤ rate) (hstart : 0 ≤ start) (a r : ℝ → ℝ)
    (ha : Continuous a) (hr : Continuous r) (han : ∀ t ∈ Icc 0 H, 0 ≤ a t)
    (he : ∀ t ∈ Icc 0 H, r t = start + ∫ s in (0 : ℝ)..t, rate * (a s - r s)) :
    0 ≤ r H := by
  have hcont : Continuous (fun t ↦ Real.exp (rate * t) * r t) := by fun_prop
  have hderiv : ∀ t ∈ Ioo 0 H,
      HasDerivAt (fun s ↦ Real.exp (rate * s) * r s) (Real.exp (rate * t) * rate * a t) t := by
    intro t ht
    have hd := (trace_integral_derivative a r ha hr he t ⟨ht.1.le,ht.2.le⟩)
      |>.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert ((((hasDerivAt_id t).const_mul rate).exp).mul hd) using 1
    · rfl
    · simp only [id_eq]; ring
  have hi : IntervalIntegrable (fun t ↦ Real.exp (rate * t) * rate * a t) volume 0 H :=
    (by fun_prop : Continuous (fun t ↦ Real.exp (rate * t) * rate * a t)).intervalIntegrable _ _
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hH
    hcont.continuousOn hderiv hi
  have hr0 : r 0 = start := by simpa using he 0 ⟨le_rfl,hH⟩
  have hn : 0 ≤ ∫ t in (0 : ℝ)..H, Real.exp (rate * t) * rate * a t :=
    intervalIntegral.integral_nonneg hH
    (fun t ht ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le hrate) (han t ht))
  simp only [mul_zero,Real.exp_zero,one_mul,hr0] at hft
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos (rate * H))).mp (by linarith)

/-- 02.12: actual fixed-mode D4 derivative and invariance for constant
amplitudes. For finite coordinates, H>=0, assembled data with nonnegative
trace rates, a nonnegative trace start, continuous state/driver, integrable
assembled forcing and the reflected equation, with zero trace innovation,
every trace stays nonnegative and has its stated D4 derivative within [0,H].
The activity nonnegativity used in this proof is derived from its floor map.
Presence's chain rule and all-horizon stochastic identification are separate. -/
theorem assembledSolution_trace_properties {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) {H : ℝ} (hH : 0 ≤ H) (u q : ℝ → C → ℝ)
    (start : MindState C n T Λ) (w x : C(HorizonTime H, MindState C n T Λ))
    (hi : IntervalIntegrable
      (fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)) volume 0 H)
    (hx : reflectedForcing hH mindFloor _ hi start w = x)
    (hw : ∀ t i l, mindTrace (w t) i l = 0)
    (hrate : ∀ l, 0 ≤ d.rate l) (hstart : ∀ i l, 0 ≤ mindTrace start i l) :
    ∀ t : HorizonTime H, ∀ i l, 0 ≤ mindTrace (x t) i l ∧
      HasDerivWithinAt (fun s ↦ mindTrace (x.IccExtend hH s) i l)
        (d.rate l * (mindActivity (x t) i - mindTrace (x t) i l)) (Icc 0 H) t := by
  intro t i l
  let a := fun s ↦ mindActivity (x.IccExtend hH s) i
  let r := fun s ↦ mindTrace (x.IccExtend hH s) i l
  have ha : Continuous a := by dsimp [a,mindActivity]; fun_prop
  have hr : Continuous r := by dsimp [r,mindTrace]; fun_prop
  have he : ∀ s ∈ Icc 0 H, r s = mindTrace start i l +
      ∫ v in (0 : ℝ)..s, d.rate l * (a v - r v) := by
    intro s hs
    change mindTrace (x.IccExtend hH s) i l = _
    rw [show x.IccExtend hH s = x ⟨s,hs⟩ from Set.IccExtend_val hH x ⟨s,hs⟩]
    exact assembledSolution_trace_integral d hH u q start w x hi hx hw i l ⟨s,hs⟩
  have han : ∀ s ∈ Icc 0 H, 0 ≤ a s := by
    intro s hs
    have hn := (productReflection_coordinates mindFloor
      (forcingInput hH _ hi start w) ⟨s,hs⟩ (.inr (.inl i))).1 rfl
    change 0 ≤ reflectedForcing hH mindFloor _ hi start w ⟨s,hs⟩ (.inr (.inl i)) at hn
    rw [hx] at hn
    dsimp [a,mindActivity]
    rw [Set.IccExtend_val hH x ⟨s,hs⟩]
    exact hn
  have hnonneg := trace_integral_nonnegative t.property.1 (hrate l) (hstart i l) a r ha hr
    (fun s hs ↦ han s ⟨hs.1,hs.2.trans t.property.2⟩)
    (fun s hs ↦ he s ⟨hs.1,hs.2.trans t.property.2⟩)
  have hderiv := trace_integral_derivative a r ha hr he t t.property
  simpa only [a,r,ContinuousMap.coe_IccExtend,Set.IccExtend_val] using And.intro hnonneg hderiv

end
end MindFormal
