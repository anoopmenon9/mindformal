import MindFormal.Run.A617Judgment.SupportTraceFrom
import MindFormal.Run.A695LogicPaper.TC7QuietIntegrals

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A constant target convolution, with its entering state retained. -/
theorem constant_convolution {rate : ℝ} (hrate : 0<rate) (start target t : ℝ) :
    expConv rate start (fun _ ↦ target) t=
      target+(start-target)*Real.exp (-rate*t) := by
  rw [expConv_eq,intervalIntegral.integral_mul_const]
  rw [← mul_assoc,expKernel_integral hrate t]
  ring

/-- D4 bounds from the actual activity on any later phase, with the same
entering trace. The rate is never replaced by an infinite-rate limit. -/
theorem native_trace_from_bounds (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) {a t lo hi : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hrate : 0<G.data.rate l)
    (hx : ∀ s∈Icc a (a+t),lo ≤ G.x s i ∧ G.x s i ≤ hi) :
    lo+(mindTrace (G.state a) i l-lo)*Real.exp (-G.data.rate l*t) ≤
      mindTrace (G.state (a+t)) i l ∧
    mindTrace (G.state (a+t)) i l ≤
      hi+(mindTrace (G.state a) i l-hi)*Real.exp (-G.data.rate l*t) := by
  have hc : Continuous (fun s ↦ mindActivity (G.state (a+s)) i) := by
    unfold mindActivity
    fun_prop
  have hlo := expConv_mono hrate ht (le_refl (mindTrace (G.state a) i l))
    intervalIntegrable_const (hc.intervalIntegrable 0 t)
    (fun s hs ↦ (hx (a+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩).1)
  have hhi := expConv_mono hrate ht (le_refl (mindTrace (G.state a) i l))
    (hc.intervalIntegrable 0 t) intervalIntegrable_const
    (fun s hs ↦ (hx (a+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩).2)
  rw [A617Judgment.native_trace_convolution_from G i l ha ht,
    ← constant_convolution hrate (mindTrace (G.state a) i l) lo t,
    ← constant_convolution hrate (mindTrace (G.state a) i l) hi t]
  exact ⟨hlo,hhi⟩

/-- A complete target quench makes the later D4 trace small by two finite
relaxations, while retaining the original raw activity noise. -/
theorem native_quiet_trace_tail (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) {a t b X : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hX : 0 ≤ X) (hrate : 0<G.data.rate l)
    (hbox : ∀ s∈Icc a (a+t),G.x s i ≤ X ∧ mindTrace (G.state s) i l ≤ X)
    (hquiet : ∀ s∈Ioc a (a+t),G.target i s=0)
    (hnoise : ∀ s∈Icc (0 : ℝ) (a+t),|G.driver s.toNNReal (.inr (.inl i))| ≤ b) :
    mindTrace (G.state (a+t)) i l ≤
      X*Real.exp (-G.data.rate l*(t/2))+
      X*Real.exp (-G.data.activity.ν*(t/2))+4*b := by
  let c := a+t/2
  let Y := X*Real.exp (-G.data.activity.ν*(t/2))+4*b
  have hca : a ≤ c := by dsimp only [c]; linarith
  have hct : c ≤ a+t := by dsimp only [c]; linarith
  have hx (s : ℝ) (hs : s∈Icc c (a+t)) : G.x s i ≤ Y := by
    have hn (z : ℝ) (hz : z∈Icc a s) :
        |G.driver z.toNNReal (.inr (.inl i))-
          G.driver a.toNNReal (.inr (.inl i))| ≤ 2*b :=
      (abs_sub _ _).trans (by
        linarith [hnoise z ⟨ha.trans hz.1,hz.2.trans hs.2⟩,
          hnoise a ⟨ha,by linarith⟩])
    have h := (G.activity_from_bounds i ha (hca.trans hs.1)
      (lo:=0) (hi:=0) le_rfl le_rfl le_rfl (by positivity : 0 ≤ 2*b)
      (fun z hz ↦ by rw [hquiet z ⟨hz.1,hz.2.trans hs.2⟩]; exact ⟨le_rfl,le_rfl⟩)
      hn).2
    have he : Real.exp (-G.data.activity.ν*(s-a)) ≤
        Real.exp (-G.data.activity.ν*(t/2)) := Real.exp_le_exp.mpr (by
      have hν := G.data.activity.ν_pos
      dsimp only [c] at hs
      nlinarith [hs.1])
    have hs0 := (G.realPath a).property.1 i
    have hstart := (hbox a ⟨le_rfl,by linarith⟩).1
    change G.x s i ≤ 0+(G.x a i-0)*Real.exp (-G.data.activity.ν*(s-a))+2*(2*b) at h
    have hm := mul_le_mul_of_nonneg_left he hX
    have hi := mul_le_mul_of_nonneg_right hstart
      (Real.exp_pos (-G.data.activity.ν*(s-a))).le
    dsimp only [Y]
    linarith
  have hc0 : 0 ≤ c := ha.trans hca
  have hbnd := (native_trace_from_bounds G i l hc0 (show 0 ≤ t/2 by positivity)
    hrate (lo:=0) (hi:=Y) (fun s hs ↦
      ⟨(G.realPath s).property.1 i,hx s (by
        dsimp only [c] at hs ⊢
        constructor <;> linarith [hs.1,hs.2])⟩)).2
  have hcend : c+t/2=a+t := by dsimp only [c]; ring
  rw [hcend] at hbnd
  have hstart := (hbox c ⟨hca,hct⟩).2
  have he := (Real.exp_pos (-G.data.rate l*(t/2))).le
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  dsimp only [Y] at hbnd hY
  nlinarith [mul_le_mul_of_nonneg_right hstart he,mul_nonneg hY he]

end
end MindFormal.A695LogicPaper.TC7
