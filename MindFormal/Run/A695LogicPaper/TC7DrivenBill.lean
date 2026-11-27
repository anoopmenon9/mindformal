import MindFormal.Run.A695LogicPaper.TC7CarriedOccupation

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory

/-- A driven instruction row still pays a quiet source's two relaxation
tails. Its loss is charged to its bounded entering coefficient, rather
than to the large row enclosure caused by the instruction itself. -/
theorem native_driven_quiet_source_bill (G : PhysicalGlobalData 6 1 Unit Unit)
    (i j : Fin 6) {a t m M E b K : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hb : 0 ≤ b) (hE : 0 ≤ E)
    (hrate : 0<G.data.rate ())
    (hβ : G.data.β=(1/2 : ℝ)) (hgain : ∀ s,G.gain s=m)
    (hpresence : ∀ s,G.p s j=mindTrace (G.state s) j ())
    (hx : ∀ s∈Icc a (a+t),∀ k,G.x s k ≤ 2)
    (hrstart : mindTrace (G.state a) j () ≤ 2)
    (hWstart : |G.W a i j| ≤ K)
    (hW : ∀ s∈Icc a (a+t),∀ k,|G.W s i k| ≤ M)
    (he : ∀ s∈Icc a (a+t),
      |G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i)| ≤ E)
    (hnoise : ∀ s∈Icc (0 : ℝ) (a+t),∀ c,|G.driver s.toNNReal c| ≤ b)
    (hsource : ∀ s∈Ioc a (a+t),G.target j s=0) :
    |G.W (a+t) i j-G.W a i j| ≤
      m*(E+12*M+2)*(2/G.data.activity.ν+2/G.data.rate ()+4*b*t)+m*K*t+4*b := by
  have hT := quiet_trace_integral G j () ha (le_add_of_nonneg_right ht)
    (by norm_num : (0 : ℝ) ≤ 2) hb (hx a ⟨le_rfl,by linarith⟩ j) hrate
    (fun s hs ↦ hnoise s hs (.inr (.inl j))) hsource
  have hTrace : (∫ s in a..(a+t),mindTrace (G.state s) j ()) ≤
      2/G.data.activity.ν+2/G.data.rate ()+4*b*t := by
    have hd := div_le_div_of_nonneg_right hrstart hrate.le
    simp only [add_sub_cancel_left] at hT
    linarith
  have hActivity : (∫ s in a..(a+t),G.x s i) ≤ 2*t := by
    have hc : Continuous (fun s ↦ G.x s i) := by
      unfold PhysicalGlobalData.x mindActivity
      fun_prop
    have h : (∫ s in a..(a+t),G.x s i) ≤ ∫ _s in a..(a+t),(2 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith : a ≤ a+t)
        (hc.intervalIntegrable _ _) intervalIntegrable_const (fun s hs ↦ hx s hs i)
    simpa only [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul,mul_comm]
      using h
  have h := native_column_carried_occupation_bill G i j () ha ht hm hM hβ hgain
    hpresence hx hW he (fun s hs ↦ hnoise s hs (.inl (i,j)))
  have hTmul := mul_le_mul_of_nonneg_left hTrace
    (by positivity : 0 ≤ m*(E+12*M+2))
  have hXmul := mul_le_mul_of_nonneg_left hActivity
    (by positivity : 0 ≤ m*|G.W a i j|/2)
  nlinarith [mul_le_mul_of_nonneg_left hWstart (mul_nonneg hm ht)]

end
end MindFormal.A695LogicPaper.TC7
