import MindFormal.Run.A640Settings.TraceActivityTangent
import MindFormal.Run.A640Settings.Trace

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
variable {C T : Type*} {n : ℕ} [Fintype C] [Finite T]
attribute [local instance] Classical.decEq Classical.propDecidable

/-- MS6.2's smooth common-mode pair. All fields are its entering holds,
primitive derivative, modes or full ODEs; no desired coordinate or
acceleration difference is supplied. -/
structure SmoothTracePair (d : MindDriftData C n T Unit) (rate ζ : ℝ) (i : C)
    (u q : ℝ → C → ℝ) (hi lo : ℝ → MindState C n T Unit) where
  initial : hi 0=lo 0
  zero_bank : ∀ j b a,mindValue (lo 0) j b a=0
  other_traces : ∀ j,j≠i → mindActivity (lo 0) j=mindTrace (lo 0) j ()
  high_ode : ∀ᶠ t in 𝓝 0,HasDerivAt hi (assembledDrift {d with rate:=fun _ ↦ rate} (u t) (q t) (hi t)) t
  low_ode : ∀ᶠ t in 𝓝 0,HasDerivAt lo (assembledDrift d (u t) (q t) (lo t)) t
  input_velocity : C → ℝ
  pulse_velocity : C → ℝ
  input_derivative : HasDerivAt u input_velocity 0
  pulse_derivative : HasDerivAt q pulse_velocity 0
  linear_residue : d.residue=fun r ↦ ζ*r ()
  relu : ∀ z,d.transform.ψ z=max z 0
  raw_positive : ∀ j,0<rawStateInput d (u 0) (q 0) (lo 0) j
  drive_derivative : C → (ℝ×ℝ) →L[ℝ] ℝ
  drive_smooth : ∀ j,HasFDerivAt (fun z : (ℝ×ℝ)×(Fin n → T → ℝ) ↦ d.drive z.1.1 z.1.2 z.2)
    ((drive_derivative j).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (Fin n → T → ℝ))) ((u 0 j,q 0 j),0)

namespace SmoothTracePair
variable {d : MindDriftData C n T Unit} {rate ζ : ℝ} {i : C}
  {u q : ℝ → C → ℝ} {hi lo : ℝ → MindState C n T Unit}
  (P : SmoothTracePair d rate ζ i u q hi lo)
include P

def coefficient (_P : SmoothTracePair d rate ζ i u q hi lo) (j : C) : ℝ :=
  let Z := assembledInputs d (u 0) (q 0) (lo 0)
  let pool₀ := pool d.activity.σ Z
  d.activity.ν*ζ*((if j=i then pool₀ else 0)-Z j)/pool₀^2*
    (rate-d.rate ())*(mindActivity (lo 0) i-mindTrace (lo 0) i ())

omit [Finite T] in
theorem trace_tangent : HasDerivAt (fun t ↦ mindTrace (hi t) i ()-mindTrace (lo t) i ())
    ((rate-d.rate ())*(mindActivity (lo 0) i-mindTrace (lo 0) i ())) 0 := by
  have hh := (hasDerivAt_pi.mp P.high_ode.self_of_nhds (.inr (.inr (.inr (i,()))))).sub
    (hasDerivAt_pi.mp P.low_ode.self_of_nhds (.inr (.inr (.inr (i,())))))
  convert hh using 1
  · rfl
  · change _=rate*(mindActivity (hi 0) i-mindTrace (hi 0) i ())-
      d.rate ()*(mindActivity (lo 0) i-mindTrace (lo 0) i ())
    rw [P.initial]
    ring

theorem acceleration (j : C) (hbranch : 0<assembledInputs d (u 0) (q 0) (lo 0) j /
    pool d.activity.σ (assembledInputs d (u 0) (q 0) (lo 0))-d.activity.g) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ mindActivity (hi s) j) t-
      deriv (fun s ↦ mindActivity (lo s) j) t) (P.coefficient j) 0 := by
  apply (trace_activity_drift_tangent d rate ζ u q P.input_velocity P.pulse_velocity hi lo
    P.initial P.zero_bank P.high_ode.self_of_nhds P.low_ode.self_of_nhds
    P.input_derivative P.pulse_derivative P.linear_residue P.drive_derivative P.drive_smooth
    P.relu P.raw_positive i P.other_traces j hbranch).congr_of_eventuallyEq
  filter_upwards [P.high_ode,P.low_ode] with t ht hl
  dsimp only [mindActivity]
  rw [(hasDerivAt_pi.mp ht (.inr (.inl j))).deriv,(hasDerivAt_pi.mp hl (.inr (.inl j))).deriv]

omit [Finite T] in
theorem goal_coefficient_sign (hζ : 0<ζ) (hrate : rate<d.rate ()) :
    (0<P.coefficient i ↔ mindActivity (lo 0) i < mindTrace (lo 0) i ()) ∧
    (P.coefficient i<0 ↔ mindTrace (lo 0) i () < mindActivity (lo 0) i) := by
  classical
  let Z := assembledInputs d (u 0) (q 0) (lo 0)
  have hZ (j : C) : 0≤Z j := d.transform.nonneg _
  have hpool := pool_pos d.activity.σ Z d.activity.σ_pos hZ
  have hsum : Z i≤∑ j,Z j := Finset.single_le_sum (fun j _ ↦ hZ j) (Finset.mem_univ i)
  have hgap : 0<pool d.activity.σ Z-Z i := by dsimp only [pool];linarith [d.activity.σ_pos]
  have ha : 0<d.activity.ν*ζ*(pool d.activity.σ Z-Z i)/(pool d.activity.σ Z)^2 :=
    div_pos (mul_pos (mul_pos d.activity.ν_pos hζ) hgap) (pow_pos hpool 2)
  have hb := mul_neg_of_pos_of_neg ha (sub_neg.mpr hrate)
  simp only [coefficient]
  change (0<(d.activity.ν*ζ*(pool d.activity.σ Z-Z i)/(pool d.activity.σ Z)^2*(rate-d.rate ()))*
      (mindActivity (lo 0) i-mindTrace (lo 0) i ()) ↔ _) ∧
    ((d.activity.ν*ζ*(pool d.activity.σ Z-Z i)/(pool d.activity.σ Z)^2*(rate-d.rate ()))*
      (mindActivity (lo 0) i-mindTrace (lo 0) i ())<0 ↔ _)
  simp only [mul_pos_iff,mul_neg_iff,hb,not_lt_of_ge hb.le,false_and,true_and,
    false_or,sub_neg,sub_pos]

end SmoothTracePair

omit [Fintype C] [Finite T] in
/-- Exact finite feedback-reversal tests. The direct kernel comparison
has its sign precisely until the actual changed-activity history pays the
opposite amount. Its finite envelope supplies strict sign protection. -/
theorem trace_feedback_reversal {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (long short : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    {t : ℝ} (ht : 0≤t)
    (hstart : mindTrace (long.state 0) i l=mindTrace (short.state 0) i l) :
    let K := (Real.exp (-long.data.rate l*t)*mindTrace (short.state 0) i l+
      long.data.rate l*(∫ s in (0:ℝ)..t,Real.exp (-long.data.rate l*(t-s))*mindActivity (short.state s) i))-
      (Real.exp (-short.data.rate l*t)*mindTrace (short.state 0) i l+
      short.data.rate l*(∫ s in (0:ℝ)..t,Real.exp (-short.data.rate l*(t-s))*mindActivity (short.state s) i))
    let F := long.data.rate l*(∫ s in (0:ℝ)..t,Real.exp (-long.data.rate l*(t-s))*
      (mindActivity (long.state s) i-mindActivity (short.state s) i))
    (mindTrace (short.state t) i l < mindTrace (long.state t) i l ↔ -K<F) ∧
    (mindTrace (long.state t) i l < mindTrace (short.state t) i l ↔ F < -K) ∧
    ∀ D,(∀ s ∈ Icc 0 t,|mindActivity (long.state s) i-mindActivity (short.state s) i|≤D) →
      (K>(1-Real.exp (-long.data.rate l*t))*D →
        mindTrace (short.state t) i l < mindTrace (long.state t) i l) ∧
      (K < -(1-Real.exp (-long.data.rate l*t))*D →
        mindTrace (long.state t) i l < mindTrace (short.state t) i l) := by
  dsimp only
  have he := paired_trace long short i l ht hstart
  refine ⟨by constructor <;> intro h <;> linarith,by constructor <;> intro h <;> linarith,?_⟩
  intro D hD
  have hb := abs_le.mp (paired_trace_feedback_bound long short i l ht hD)
  constructor <;> intro h <;> linarith

end
end MindFormal.A640Settings
