import MindFormal.Run.A695LogicPaper.TC7WriteEnvelope
import MindFormal.Tools.A695LogicPaper.TC7StrictBarrier

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A short instruction pays its actual finite duration. The complete
row enclosure closes by continuity; no coefficient tube is assumed. -/
theorem native_short_row_tube (G : PhysicalGlobalData 6 1 Unit Unit) (i : Fin 6)
    {a H m M E b ρ : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (hm : 0 ≤ m)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hρ : 0<ρ)
    (hpaid : m*(E+2+13*(M+ρ))*H+2*b<ρ)
    (hβ : G.data.β=(1/2 : ℝ)) (hgain : ∀ t,actualGain G t=m)
    (hpresence : ∀ j t,actualPresence G j t=mindTrace (G.state t) j ())
    (hstart : ∀ j,|G.W a i j| ≤ M)
    (hx : ∀ t∈Icc a (a+H),∀ k,G.x t k ≤ 2)
    (hr : ∀ t∈Icc a (a+H),∀ j,mindTrace (G.state t) j () ≤ 2)
    (he : ∀ t∈Icc a (a+H),
      |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤ E)
    (hnoise : ∀ t∈Icc (0 : ℝ) (a+H),∀ j,
      |G.driver t.toNNReal (.inl (i,j))| ≤ b) :
    ∀ t∈Icc (0 : ℝ) H,∀ j,|G.W (a+t) i j-G.W a i j|<ρ := by
  apply finite_strict_barrier
  · intro j
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  · intro j
    simpa only [add_zero,sub_self,abs_zero] using hρ
  · intro t ht hprefix j
    let C := m*(E+2+13*(M+ρ))
    have hC : 0 ≤ C := by positivity
    have hrow (s : ℝ) (hs : s∈Icc a (a+t)) : ‖relationRow G i s‖ ≤ M+ρ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M+ρ)).mpr
      intro k
      have hp := hprefix (s-a) ⟨by linarith [hs.1],by linarith [hs.2]⟩ k
      rw [add_sub_cancel] at hp
      have hab := abs_sub_le (G.W s i k) (G.W a i k) 0
      simp only [sub_zero] at hab
      change |G.W s i k| ≤ _
      linarith [hstart k]
    have hcoeff (s : ℝ) (hs : s∈Icc a (a+t)) :
        |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j))| ≤ C := by
      have hsH : s∈Icc a (a+H) := ⟨hs.1,by linarith [hs.2,ht.2]⟩
      have h := native_half_writer_bound G i j () hm hβ (hgain s) (hpresence j s)
        (hx s hsH) (hr s hsH j) (he s hsH)
      exact h.trans (by dsimp only [C]; nlinarith [hrow s hs])
    have hinc := physicalGlobal_increment G (.inl (i,j)) rfl ha
      (show a ≤ a+t by linarith [ht.1])
    have hd := physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) ha
      (show a ≤ a+t by linarith [ht.1])
    have hI : |∫ s in a..(a+t),
        assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j))| ≤ C*t := by
      have h := (intervalIntegral.norm_integral_le_integral_norm
        (show a ≤ a+t by linarith [ht.1])).trans
        (intervalIntegral.integral_mono_on (by linarith [ht.1]) hd.norm
          intervalIntegrable_const hcoeff)
      simpa only [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul,mul_comm,
        Real.norm_eq_abs]
        using h
    have hn : |G.driver (a+t).toNNReal (.inl (i,j))-
        G.driver a.toNNReal (.inl (i,j))| ≤ 2*b := (abs_sub _ _).trans (by
      linarith [hnoise (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ j,
        hnoise a ⟨ha,by linarith⟩ j])
    change |G.state (a+t) (.inl (i,j))-G.state a (.inl (i,j))|<ρ
    rw [hinc]
    exact ((abs_add_le _ _).trans (add_le_add hI hn)).trans_lt (by
      have hmul := mul_le_mul_of_nonneg_left ht.2 hC
      linarith)

end
end MindFormal.A695LogicPaper.TC7
