import MindFormal.Run.A695LogicPaper.TC7CarriedOccupation

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- When both response and cue are quiet, the complete link cost is paid
by the two finite relaxation tails and the original innovation allowance.
There is no long-window loss charged at a fictitious frozen activity. -/
theorem native_quiet_phase_bill (G : PhysicalGlobalData 6 1 Unit Unit)
    (i j : Fin 6) {a t m M E b : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hb : 0 ≤ b) (hE : 0 ≤ E) (hrate : 0<G.data.rate ())
    (hβ : G.data.β=(1/2 : ℝ)) (hgain : ∀ s,G.gain s=m)
    (hpresence : ∀ s,G.p s j=mindTrace (G.state s) j ())
    (hx : ∀ s∈Icc a (a+t),∀ k,G.x s k ≤ 2)
    (hrstart : mindTrace (G.state a) j () ≤ 2)
    (hW : ∀ s∈Icc a (a+t),∀ k,|G.W s i k| ≤ M)
    (he : ∀ s∈Icc a (a+t),
      |G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i)| ≤ E)
    (hnoise : ∀ s∈Icc (0 : ℝ) (a+t),∀ c,|G.driver s.toNNReal c| ≤ b)
    (hsource : ∀ s∈Ioc a (a+t),G.target j s=0)
    (hreceiver : ∀ s∈Ioc a (a+t),G.target i s=0) :
    |G.W (a+t) i j-G.W a i j| ≤
      m*(E+12*M+2)*(2/G.data.activity.ν+2/G.data.rate ()+4*b*t)+
        (m*|G.W a i j|/2)*(2/G.data.activity.ν+4*b*t)+4*b := by
  have hstart (k : Fin 6) : G.x a k ≤ 2 := hx a ⟨le_rfl,le_add_of_nonneg_right ht⟩ k
  have hT := quiet_trace_integral G j () ha (le_add_of_nonneg_right ht)
    (by norm_num : (0 : ℝ) ≤ 2) hb (hstart j) hrate
    (fun s hs ↦ hnoise s hs (.inr (.inl j))) hsource
  have hX := quiet_activity_integral G i ha (le_add_of_nonneg_right ht) hb (hstart i)
    (fun s hs ↦ hnoise s hs (.inr (.inl i))) hreceiver
  have hTrace : (∫ s in a..(a+t),mindTrace (G.state s) j ()) ≤
      2/G.data.activity.ν+2/G.data.rate ()+4*b*t := by
    have hd := div_le_div_of_nonneg_right hrstart hrate.le
    simp only [add_sub_cancel_left] at hT
    linarith
  have hActivity : (∫ s in a..(a+t),G.x s i) ≤ 2/G.data.activity.ν+4*b*t := by
    simp only [add_sub_cancel_left] at hX
    have hz := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      G.data.activity.ν_pos.le) (Real.exp_pos (-G.data.activity.ν*t)).le
    nlinarith
  have h := native_column_carried_occupation_bill G i j () ha ht hm hM hβ hgain
    hpresence hx hW he (fun s hs ↦ hnoise s hs (.inl (i,j)))
  have hTmul := mul_le_mul_of_nonneg_left hTrace
    (by positivity : 0 ≤ m*(E+12*M+2))
  have hXmul := mul_le_mul_of_nonneg_left hActivity
    (by positivity : 0 ≤ m*|G.W a i j|/2)
  linarith

end
end MindFormal.A695LogicPaper.TC7
