import MindFormal.Example.A695LogicPaper.TC7NativeFields
import MindFormal.Run.A695LogicPaper.TC7TraceBounds

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests

/-- The original carried traces remain outside the compact residue
support throughout a sufficiently short read. No trace is reset, frozen
or removed from its equation. -/
theorem native_read_residue_zero {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    {ε noise p L : ℝ} (hε : 0<ε) (G : PhysicalGlobalData 6 1 Unit Unit)
    (hd : G.data=(smallInstance hν hlam ε hε noise).drift)
    (hp : 0 ≤ p) (hL : G.data.rate ()*L ≤ 1/1000)
    (hcue : 9/10 ≤ mindTrace (G.state p) 2 ())
    (hother : ∀ i : Fin 6,i≠2 → mindTrace (G.state p) i () ≤ 1/1000)
    (hx : ∀ s∈Icc p (p+L),∀ i,G.x s i ≤ 2) :
    ∀ s∈Icc p (p+L),∀ i,G.data.residue (mindTrace (G.state s) i)=0 := by
  have hfields := small_fields hν hlam ε hε noise G hd
  have hrate : 0<G.data.rate () := by rw [hfields.2.1]; exact_mod_cast hlam
  have hres := hfields.2.2.2.2.2.2.2.2.2
  intro s hs i
  have ht0 : 0 ≤ s-p := by linarith [hs.1]
  have htL : s-p ≤ L := by linarith [hs.2]
  have hpaid : G.data.rate ()*(s-p) ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_left htL hrate.le).trans hL
  have he0 := (Real.exp_pos (-G.data.rate ()*(s-p))).le
  have he1 : Real.exp (-G.data.rate ()*(s-p)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    nlinarith)
  have helo : 1-G.data.rate ()*(s-p) ≤ Real.exp (-G.data.rate ()*(s-p)) := by
    have h := Real.add_one_le_exp (-G.data.rate ()*(s-p))
    linarith
  have hbound := native_trace_from_bounds G i () hp ht0 hrate
    (lo:=0) (hi:=2) (fun z hz ↦
      ⟨(G.realPath z).property.1 i,hx z ⟨hz.1,by linarith [hz.2,hs.2]⟩ i⟩)
  rw [add_sub_cancel] at hbound
  rw [hres]
  apply (controlledResidue_spec ε).2.2.2.1
  by_cases hi : i=2
  · subst i
    have hlo := mul_le_mul_of_nonneg_right hcue he0
    simp only [sub_zero,zero_add] at hbound
    have htrace : (13/100 : ℝ) ≤ mindTrace (G.state s) 2 () := by
      nlinarith [hbound.1]
    exact fun hin ↦ (not_lt.mpr htrace) hin.2
  · have hr0 : 0 ≤ mindTrace (G.state p) i () := (G.realPath p).property.2 i ()
    have hm := mul_le_mul_of_nonneg_left he1 hr0
    have htrace : mindTrace (G.state s) i () ≤ (1/100 : ℝ) := by
      nlinarith [hbound.2,hother i hi]
    exact fun hin ↦ (not_lt.mpr htrace) hin.1

end
end MindFormal.A695LogicPaper.TC7
