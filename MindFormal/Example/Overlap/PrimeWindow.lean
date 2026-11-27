import MindFormal.Example.Overlap.ActivityBounds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Rate-one sender priming on a subinterval of the original own run.
The entering activities and D4 traces are retained, including for self-links. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set

theorem activity_constant_band (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) {T s t c d : ℝ} (i : Fin 18)
    (hξ : DriverBound X T) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hd0 : 0 ≤ d) (hcd : 0 ≤ c-d)
    (hT : ∀ u ∈ Ioc s t, c-d ≤ X.target i u ∧ X.target i u ≤ c) :
    |mindActivity (X.state t) i-
      ReflectedLinear.settlingActivity c (mindActivity (X.state s) i) (t-s)| ≤ d+4*bN := by
  have hν : X.data.activity.ν = 1 := by
    rw [hd]
    norm_num [mind,base,RationalMind.toInstance,EquationInstance.drift,CoholdingExample.rationalData]
  have hc : 0 ≤ c := by linarith
  have hh := X.activity_from_bounds i hs hst hcd hc (by linarith : c-d ≤ c)
    (by have := bN_pos; positivity : 0 ≤ 2*bN) hT
    (fun u hu ↦ driver_increment hξ hs (hs.trans hu.1) (hst.trans htT) (hu.2.trans htT) _)
  rw [hν] at hh
  have he0 := (Real.exp_pos (-(t-s))).le
  have he1 : Real.exp (-(t-s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he := mul_nonneg hd0 he0
  have he' := mul_le_mul_of_nonneg_left he1 hd0
  simp only [referenceActivity,ReflectedLinear.settlingActivity,neg_mul,one_mul] at hh ⊢
  apply abs_le.mpr
  constructor <;> nlinarith [hh.1,hh.2]

theorem prime_sender_activity (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) {T s t : ℝ} (j : Fin 18)
    (hξ : DriverBound X T) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hbox : ∀ u ∈ Ioc s t, teachingBox (X.state u))
    (hin : ∀ u ∈ Ioc s t, X.input u = singleInput j U0) :
    |mindActivity (X.state t) j-
      ReflectedLinear.settlingActivity p (mindActivity (X.state s) j) (t-s)| ≤ d0/4+4*bN := by
  apply activity_constant_band X hd j hξ hs hst htT
    (by have := d0_pos; positivity) prime_budgets.2.1.le
  intro u hu
  rw [actual_target X hd,hin u hu]
  exact (prime_targets (hbox u hu) (pulse_interval X u) j).2

theorem prime_other_activity (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) {T s t : ℝ} (j i : Fin 18) (hij : i ≠ j)
    (hξ : DriverBound X T) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hbox : ∀ u ∈ Ioc s t, teachingBox (X.state u))
    (hin : ∀ u ∈ Ioc s t, X.input u = singleInput j U0) :
    |mindActivity (X.state t) i-
      ReflectedLinear.settlingActivity 0 (mindActivity (X.state s) i) (t-s)| ≤ 4*bN := by
  have hh := activity_constant_band X hd (c := 0) (d := 0) i hξ hs hst htT
    le_rfl (by norm_num) (fun u hu ↦ by
      rw [actual_target X hd,hin u hu,
        (prime_targets (hbox u hu) (pulse_interval X u) j).1 i hij]
      constructor <;> norm_num)
  simpa only [zero_add] using hh

private theorem trace_reference_bound {c x0 r0 τ : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : x0 ∈ Icc (0 : ℝ) 1)
    (hr : r0 ∈ Icc (0 : ℝ) 1) (hτ : 0 ≤ τ) :
    |ReflectedLinear.settlingTrace c x0 r0 τ-c| ≤ (1+τ)*Real.exp (-τ) := by
  have hr' : |r0-c| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1,hc.2,hr.1,hr.2],by linarith [hc.1,hc.2,hr.1,hr.2]⟩
  have hx' : |x0-c| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1,hc.2,hx.1,hx.2],by linarith [hc.1,hc.2,hx.1,hx.2]⟩
  have he := (Real.exp_pos (-τ)).le
  have h1 := mul_le_mul_of_nonneg_right hr' he
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx' hτ) he
  calc
    _ = |(r0-c)*Real.exp (-τ)+(x0-c)*τ*Real.exp (-τ)| := by congr 1; dsimp [ReflectedLinear.settlingTrace]; ring
    _ ≤ |(r0-c)*Real.exp (-τ)|+|(x0-c)*τ*Real.exp (-τ)| := abs_add_le _ _
    _ ≤ (1+τ)*Real.exp (-τ) := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg he,abs_of_nonneg hτ]
      nlinarith

/-- The two strict trace conclusions (17), obtained without a trace reset
or a noiseless-trace approximation. The first-exit W bound remains explicit. -/
theorem prime_trace_end (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) {T s : ℝ} (j : Fin 18)
    (hξ : DriverBound X T) (hs : 0 ≤ s) (htT : s+L ≤ T)
    (hstart : teachingBox (X.state s))
    (hbox : ∀ u ∈ Ioc s (s+L), teachingBox (X.state u))
    (hin : ∀ u ∈ Ioc s (s+L), X.input u = singleInput j U0) :
    |mindTrace (X.state (s+L)) j ()-p| < d0 ∧
      ∀ i, i ≠ j → mindTrace (X.state (s+L)) i () < d0/2 := by
  have hL := L_pos.le
  have hp : p ∈ Icc (0 : ℝ) 1 := by norm_num [p]
  have ht : s ≤ s+L := by linarith
  have hsx (i : Fin 18) : mindActivity (X.state s) i ∈ Icc (0 : ℝ) 1 :=
    ⟨hstart.1.1 i,hstart.2.1 i⟩
  have hsr (i : Fin 18) : mindTrace (X.state s) i () ∈ Icc (0 : ℝ) 1 :=
    ⟨hstart.1.2 i (),hstart.2.2.1 i⟩
  have hsend := trace_enclosure X hd j hs ht (fun u hu ↦
    prime_sender_activity X hd j hξ hs hu.1.le (hu.2.le.trans htT)
      (fun v hv ↦ hbox v ⟨hv.1,hv.2.trans hu.2.le⟩)
      (fun v hv ↦ hin v ⟨hv.1,hv.2.trans hu.2.le⟩))
  have hsub : s+L-s = L := by ring
  rw [hsub] at hsend
  have hr := trace_reference_bound hp (hsx j) (hsr j) hL
  have he := (Real.exp_pos (-L)).le
  have hdpos : 0 ≤ d0/4+4*bN := by have := d0_pos; have := bN_pos; positivity
  have hsnd : |mindTrace (X.state (s+L)) j ()-p| ≤
      (d0/4+4*bN)*(1-Real.exp (-L))+(1+L)*Real.exp (-L) :=
    (abs_sub_le _ _ _).trans (add_le_add hsend hr)
  constructor
  · have hb := prime_length_spec.2
    have hh := mul_nonneg hdpos he
    dsimp [bN] at *
    linarith [d0_pos]
  · intro i hij
    have hoth := trace_enclosure X hd i hs ht (fun u hu ↦
      prime_other_activity X hd j i hij hξ hs hu.1.le (hu.2.le.trans htT)
        (fun v hv ↦ hbox v ⟨hv.1,hv.2.trans hu.2.le⟩)
        (fun v hv ↦ hin v ⟨hv.1,hv.2.trans hu.2.le⟩))
    rw [hsub] at hoth
    have hr := trace_reference_bound (c := 0) (by norm_num) (hsx i) (hsr i) hL
    have hh : |mindTrace (X.state (s+L)) i ()-0| ≤
        4*bN*(1-Real.exp (-L))+(1+L)*Real.exp (-L) :=
      (abs_sub_le _ _ _).trans (add_le_add hoth hr)
    have hv := (abs_le.mp hh).2
    have hb := prime_length_spec.2
    have hn : 0 ≤ 4*bN*Real.exp (-L) := by have := bN_pos; positivity
    dsimp [bN] at *
    linarith [d0_pos]

end
end MindFormal.OverlapSource
