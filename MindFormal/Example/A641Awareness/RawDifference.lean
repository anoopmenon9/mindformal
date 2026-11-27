import MindFormal.Example.A641Awareness.ParameterDifference
import MindFormal.Tools.A641Awareness.PairedDerivative
import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators

abbrev ca : Coord := .inr (.inl 0)
abbrev cw : Coord := .inl (0,0)
abbrev cr : Coord := .inr (.inr (.inr (0,())))
abbrev cv (b : Fin 2) : Coord := .inr (.inr (.inl (0,b,())))

def raw (s : Coord → ℝ) : ℝ :=
  (2/3:ℝ)*(1+(1/4:ℝ)*(s (cv 0)^2/(1+s (cv 0)^2)+s (cv 1)^2/(1+s (cv 1)^2)))+
    s cr/(1+s cr)+s cw*s ca

def rawDirection (z d : Coord → ℝ) : ℝ :=
  (1/3:ℝ)*(z (cv 0)*d (cv 0)/(1+z (cv 0)^2)^2+
    z (cv 1)*d (cv 1)/(1+z (cv 1)^2)^2)+d cr/(1+z cr)^2+
    z cw*d ca+z ca*d cw

theorem raw_smooth (z : Coord → ℝ) (hr : 1+z cr ≠ 0) : ContDiffAt ℝ 1 raw z := by
  unfold raw
  fun_prop (disch := positivity)

theorem raw_direction (z d : Coord → ℝ) (hr : 1+z cr ≠ 0) :
    fderiv ℝ raw z d=rawDirection z d := by
  have ha (c : Coord) : HasDerivAt (fun t : ℝ ↦ z c+t*d c) (d c) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (d c)).const_add (z c)
  have hv (b : Fin 2) := (ha (cv b)).pow 2
  have hv0 := hv 0
  have hv1 := hv 1
  have hden (b : Fin 2) : 1+z (cv b)^2 ≠ 0 := ne_of_gt (by positivity)
  have hval (b : Fin 2) := (hv b).div ((hv b).const_add 1)
    (by simpa only [Pi.pow_apply,zero_mul,add_zero] using hden b)
  have ht := (((hval 0).add (hval 1)).const_mul (1/4:ℝ)).const_add 1 |>.const_mul (2/3:ℝ)
  have htr := (ha cr).div ((ha cr).const_add 1) (by simpa only [zero_mul,add_zero] using hr)
  have hw := (ha cw).mul (ha ca)
  have hh := (ht.add htr).add hw
  have he : HasDerivAt (fun t : ℝ ↦ raw (z+t • d)) (rawDirection z d) 0 := by
    convert hh using 1
    · rfl
    · simp only [zero_mul,add_zero]
      dsimp [rawDirection]
      field_simp
      ring
  have hline : HasDerivAt (fun t : ℝ ↦ z+t • d) d 0 := by
    apply hasDerivAt_pi.mpr
    intro c
    exact ha c
  have hc := ((raw_smooth z hr).differentiableAt (by norm_num)).hasFDerivAt
  have hc' : HasFDerivAt raw (fderiv ℝ raw z) (z+(0:ℝ) • d) := by simpa using hc
  have hc'' : HasDerivAt (fun t : ℝ ↦ raw (z+t • d)) (fderiv ℝ raw z d) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (l:=raw) (l':=fderiv ℝ raw z) hc' hline
  exact hc''.unique he

/-- Equal original rough innovations cancel before applying the smooth
complete raw-input map. No individual Brownian path derivative is assumed. -/
theorem raw_paired (R S : ℝ → Coord → ℝ) (z d : Coord → ℝ)
    (hR : ContinuousAt R 0) (hS : ContinuousAt S 0)
    (hzR : R 0=z) (hzS : S 0=z) (hr : 1+z cr ≠ 0)
    (hd : ∀ c,HasDerivWithinAt (fun t ↦ R t c-S t c) (d c) (Ici 0) 0) :
    HasDerivWithinAt (fun t ↦ raw (R t)-raw (S t)) (rawDirection z d) (Ici 0) 0 := by
  have hh := paired_derivative raw (fderiv ℝ raw z) R S z d
    ((raw_smooth z hr).hasStrictFDerivAt (by norm_num)) hR hS hzR hzS
    (hasDerivWithinAt_pi.mpr hd)
  rwa [raw_direction z d hr] at hh


variable {Ω : Type*} [MeasurableSpace Ω]

/-- Complete native raw-support difference at the entering preparation,
with the actual first action and its strict-past return derived internally. -/
theorem quiet_raw_derivative (P Q : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (hnoise : P.noise=Q.noise)
    (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ)
    (hx : 0 < x) (hv : 0 ≤ v 0-v 1/2)
    (hq : (x:ℝ)+(Real.tanh (v 0)+Real.tanh (v 1))/10 < 10) :
    ∀ᵐ ω ∂G.μ,HasDerivWithinAt
      (fun t ↦ raw ((global P G hG x r W v ω).state t)-
        raw ((global Q G hG x r W v ω).state t))
      (rawDirection (start x r W v).val
        (assembledDrift (mind P).drift (fun _ ↦ 2) 0 (start x r W v).val-
          assembledDrift (mind Q).drift (fun _ ↦ 2) 0 (start x r W v).val)) (Ici 0) 0 := by
  have hall := (ae_all_iff).mpr (fun c ↦ quiet_difference_derivative
    P Q G hG hnoise x r W v hx hv hq c)
  filter_upwards [hall] with ω hω
  exact raw_paired _ _ _ _
    (global P G hG x r W v ω).state.continuous.continuousAt
    (global Q G hG x r W v ω).state.continuous.continuousAt
    (global_start P G hG x r W v ω) (global_start Q G hG x r W v ω)
    (ne_of_gt (by change 0 < 1+(r:ℝ);positivity)) hω

end
end MindFormal.A641Awareness.ParameterFamily
