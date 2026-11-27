import MindFormal.Run.A695LogicPaper.TC7StateBox
import MindFormal.Run.TraceWindowBounds

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

private theorem activity_integrable (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (a t : ℝ) : IntervalIntegrable (fun s ↦ G.x s i) volume a t := by
  have h : Continuous (fun s ↦ G.x s i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  exact h.intervalIntegrable _ _

private theorem trace_integrable (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) (a t : ℝ) :
    IntervalIntegrable (fun s ↦ mindTrace (G.state s) i l) volume a t := by
  have h : Continuous (fun s ↦ mindTrace (G.state s) i l) := by
    unfold mindTrace
    fun_prop
  exact h.intervalIntegrable _ _

/-- Integrating the original carried D4 equation retains both endpoint
traces. No stochastic trace or reinitialized state is introduced. -/
theorem trace_integral_identity (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    G.data.rate l*(∫ s in a..t,mindTrace (G.state s) i l)=
      G.data.rate l*(∫ s in a..t,G.x s i)+
        mindTrace (G.state a) i l-mindTrace (G.state t) i l := by
  have h := physicalGlobal_increment G (.inr (.inr (.inr (i,l)))) rfl ha hat
  change mindTrace (G.state t) i l-mindTrace (G.state a) i l=
    (∫ s in a..t,G.data.rate l*(G.x s i-mindTrace (G.state s) i l))+
      (mindTrace (G.driver t.toNNReal) i l-mindTrace (G.driver a.toNNReal) i l) at h
  rw [G.driver_trace,G.driver_trace,sub_self,add_zero,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (activity_integrable G i a t)
      (trace_integrable G i l a t)] at h
  linarith

/-- A quiet target pays activity occupation by its decaying initial state
and the original raw innovation allowance, including the activity floor. -/
theorem quiet_activity_integral (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t X b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hb : 0 ≤ b)
    (hstart : G.x a i ≤ X)
    (hnoise : ∀ s∈Icc (0 : ℝ) t,|G.driver s.toNNReal (.inr (.inl i))| ≤ b)
    (hquiet : ∀ s∈Ioc a t,G.target i s=0) :
    (∫ s in a..t,G.x s i) ≤ 
      X/G.data.activity.ν*(1-Real.exp (-G.data.activity.ν*(t-a)))+4*b*(t-a) := by
  let ν := G.data.activity.ν
  have hν : 0<ν := G.data.activity.ν_pos
  have hE : Continuous (fun s : ℝ ↦ Real.exp (-ν*(s-a))) := by fun_prop
  have hle : (∫ s in a..t,G.x s i) ≤ 
      ∫ s in a..t,(Real.exp (-ν*(s-a))*X+4*b) := by
    apply intervalIntegral.integral_mono_on hat (activity_integrable G i a t)
      (((hE.mul continuous_const).add continuous_const).intervalIntegrable a t)
    intro s hs
    have hn (z : ℝ) (hz : z∈Icc a s) :
        |G.driver z.toNNReal (.inr (.inl i))-
          G.driver a.toNNReal (.inr (.inl i))| ≤ 2*b :=
      (abs_sub _ _).trans (by
        linarith [hnoise z ⟨ha.trans hz.1,hz.2.trans hs.2⟩,
          hnoise a ⟨ha,hat⟩])
    have h := (G.activity_from_bounds i ha hs.1 (lo:=0) (hi:=0)
      le_rfl le_rfl le_rfl (by positivity : 0 ≤ 2*b)
      (fun z hz ↦ by rw [hquiet z ⟨hz.1,hz.2.trans hs.2⟩]; exact ⟨le_rfl,le_rfl⟩)
      hn).2
    simp only [referenceActivity,sub_zero,zero_add] at h
    change G.x s i ≤ Real.exp (-ν*(s-a))*X+4*b
    change G.x s i ≤ G.x a i*Real.exp (-ν*(s-a))+2*(2*b) at h
    nlinarith [mul_le_mul_of_nonneg_right hstart (Real.exp_pos (-ν*(s-a))).le]
  have hprime (s : ℝ) : HasDerivAt (fun z ↦ Real.exp (-ν*(z-a)))
      (-ν*Real.exp (-ν*(s-a))) s := by
    convert (((hasDerivAt_id s).sub_const a).const_mul (-ν)).exp using 1
    all_goals simp only [id_eq]
    all_goals ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s∈uIcc a t) ↦ hprime s)
    ((continuous_const.mul hE).intervalIntegrable a t)
  rw [intervalIntegral.integral_const_mul] at hI
  simp only [sub_self,mul_zero,Real.exp_zero] at hI
  have hval : (∫ s in a..t,Real.exp (-ν*(s-a)))=
      (1-Real.exp (-ν*(t-a)))/ν := (eq_div_iff hν.ne').mpr (by linarith)
  have hEX : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-ν*(s-a))*X) volume a t := by
    have hc : Continuous (fun s : ℝ ↦ Real.exp (-ν*(s-a))*X) := by fun_prop
    exact hc.intervalIntegrable a t
  rw [intervalIntegral.integral_add hEX
    intervalIntegrable_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const,smul_eq_mul,hval] at hle
  convert hle using 1
  ring

/-- Complete quiet presence occupation, with the entering trace retained. -/
theorem quiet_trace_integral (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) {a t X b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hX : 0 ≤ X) (hb : 0 ≤ b) (hstart : G.x a i ≤ X) (hrate : 0<G.data.rate l)
    (hnoise : ∀ s∈Icc (0 : ℝ) t,|G.driver s.toNNReal (.inr (.inl i))| ≤ b)
    (hquiet : ∀ s∈Ioc a t,G.target i s=0) :
    (∫ s in a..t,mindTrace (G.state s) i l) ≤ X/G.data.activity.ν+
      mindTrace (G.state a) i l/G.data.rate l+4*b*(t-a) := by
  have h := trace_integral_identity G i l ha hat
  have hx := quiet_activity_integral G i ha hat hb hstart hnoise hquiet
  have hn := (G.realPath t).property.2 i l
  have hd : G.data.rate l*(mindTrace (G.state a) i l/G.data.rate l)=
      mindTrace (G.state a) i l := mul_div_cancel₀ _ hrate.ne'
  change 0 ≤ mindTrace (G.state t) i l at hn
  have hr : (∫ s in a..t,mindTrace (G.state s) i l) ≤ 
      (∫ s in a..t,G.x s i)+mindTrace (G.state a) i l/G.data.rate l := by
    nlinarith
  have he := mul_nonneg (div_nonneg hX G.data.activity.ν_pos.le)
    (Real.exp_pos (-G.data.activity.ν*(t-a))).le
  nlinarith

end
end MindFormal.A695LogicPaper.TC7
