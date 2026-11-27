import MindFormal.Example.Overlap.Experiment
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Bounds on the actual original trajectory. No cap on III's learned
values is needed, and native attention may follow any of its allowed histories. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped NNReal

def DriverBound (X : PhysicalGlobalData 18 1 Unit Unit) (T : ℝ) : Prop :=
  ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∀ c, |X.driver t c| ≤ bN

theorem driver_increment {X : PhysicalGlobalData 18 1 Unit Unit} {T s t : ℝ}
    (hξ : DriverBound X T) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsT : s ≤ T) (htT : t ≤ T)
    (c : Coord) : |X.driver t.toNNReal c-X.driver s.toNNReal c| ≤ 2*bN := by
  have h1 := hξ t.toNNReal (by simpa only [Real.coe_toNNReal _ ht] using htT) c
  have h0 := hξ s.toNNReal (by simpa only [Real.coe_toNNReal _ hs] using hsT) c
  exact (abs_sub _ _).trans (by linarith)

theorem pulse_interval (X : PhysicalGlobalData 18 1 Unit Unit) (t : ℝ) (i : Fin 18) :
    X.pulse t i ∈ Icc (0 : ℝ) 1 := by
  rcases (show X.pulse t i = 0 ∨ X.pulse t i = 1 by simpa using X.pulse_mem t i) with h | h <;>
    simp [h]

theorem activity_envelope (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (hx0 : X.state 0 = 0) {T t : ℝ}
    (hξ : DriverBound X T) (ht : t ∈ Icc 0 T) (i : Fin 18) :
    mindActivity (X.state t) i ≤ p+4*bN := by
  have hg : X.data.activity.g = gate := by
    rw [hd]
    norm_num [mind,base,RationalMind.toInstance,EquationInstance.drift,CoholdingExample.rationalData,gate]
  have hν : X.data.activity.ν = 1 := by
    rw [hd]
    norm_num [mind,base,RationalMind.toInstance,EquationInstance.drift,CoholdingExample.rationalData]
  have hp : 0 ≤ p := by norm_num [p]
  have hh := X.activity_from_bounds i (a := 0) (t := t) (lo := 0) (hi := p) (b := 2*bN)
    le_rfl ht.1 le_rfl hp hp (by have := bN_pos; positivity)
    (fun r _ ↦ ⟨(X.target_bounds i r).1,by
      have hh := (X.target_bounds i r).2.le
      rw [hg] at hh
      norm_num [p,gate] at hh ⊢
      exact hh⟩)
    (fun r hr ↦ driver_increment hξ le_rfl hr.1 (ht.1.trans ht.2) (hr.2.trans ht.2) _)
  have hz : mindActivity (X.state 0) i = 0 := by rw [hx0]; rfl
  rw [hν,hz] at hh
  have he : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  simp only [referenceActivity,neg_mul,one_mul,zero_sub,sub_zero] at hh
  nlinarith [hh.2]

theorem activity_trace_unit_box (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (hx0 : X.state 0 = 0) {T t : ℝ}
    (hξ : DriverBound X T) (ht : t ∈ Icc 0 T) :
    (∀ i, mindActivity (X.state t) i ≤ 1) ∧ (∀ i, mindTrace (X.state t) i () ≤ 1) := by
  have hx (s : ℝ) (hs : s ∈ Icc 0 t) (i : Fin 18) : mindActivity (X.state s) i ≤ 1 :=
    (activity_envelope X hd hx0 hξ ⟨hs.1,hs.2.trans ht.2⟩ i).trans small_constants.2.2.2.le
  refine ⟨hx t ⟨ht.1,le_rfl⟩,fun i ↦ ?_⟩
  exact X.trace_le ht.1 le_rfl (fun i l ↦ by rw [hx0]; exact zero_le_one) hx i ()

theorem actual_target (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (t : ℝ) (i : Fin 18) :
    X.target i t = fullTarget (X.input t) (X.pulse t) (X.state t) i := by
  change normalizedTarget X.data.activity.σ X.data.activity.g
    (assembledInputs X.data (X.input t) (X.pulse t) (X.state t)) i = _
  rw [hd]
  exact target_identification _ _ _ _ _

theorem trace_enclosure (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (i : Fin 18) {s t c x0 d : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hx : ∀ u ∈ Ioo s t,
      |mindActivity (X.state u) i-ReflectedLinear.settlingActivity c x0 (u-s)| ≤ d) :
    |mindTrace (X.state t) i ()-
      ReflectedLinear.settlingTrace c x0 (mindTrace (X.state s) i ()) (t-s)| ≤
      d*(1-Real.exp (-(t-s))) := by
  apply ReflectedLinear.trace_enclosure hst (fun u ↦ mindTrace (X.state u) i ())
    (fun u ↦ mindActivity (X.state u) i)
    ((continuous_apply _).comp X.state.continuous).continuousOn _ hx
  intro u hu
  have hu0 : 0 < u := hs.trans_lt hu.1
  have ht := (physicalGlobal_trace_derivative X u hu0.le i ()).hasDerivAt (Ici_mem_nhds hu0)
  have hr : X.data.rate () = 1 := by
    rw [hd]
    norm_num [mind,base,RationalMind.toInstance,EquationInstance.drift,CoholdingExample.rationalData]
  simpa only [hr,one_mul] using ht

end
end MindFormal.OverlapSource
