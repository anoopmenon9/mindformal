import MindFormal.Run.A617Transaction.SourceRead
import MindFormal.Tools.A617Transaction.SourceTest
import MindFormal.Run.ScoreCorridor
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

/-- S5--S6 from the actual reflected I equation. Its target contains
the whole pool, all current II/III writes, D4, focus and returned input.
No output contrast or successful native report is an input. -/
theorem source_native_read_error (G : PhysicalGlobalData N n V Λ) (seen imagined : Fin N)
    {ell P Z θ d0 dT bx dR : ℝ} (hell : 0 ≤ ell) (hb : 0 ≤ bx)
    (hinit : |mindActivity (G.state 0) seen-mindActivity (G.state 0) imagined| ≤ d0)
    (targetS targetI : ℝ)
    (hcontrast : targetS-targetI=(Z-θ)/P)
    (htarget : ∀ t ∈ Icc 0 ell,
      |G.target seen t-targetS| ≤ dT ∧ |G.target imagined t-targetI| ≤ dT)
    (hnoise : ∀ t ∈ Icc 0 ell,
      |G.driver t.toNNReal (.inr (.inl seen))| ≤ bx ∧
      |G.driver t.toNNReal (.inr (.inl imagined))| ≤ bx)
    (RS RI : ℝ) (hvalue : |RS-RI| ≤ dR) :
    |(mindActivity (G.state ell) seen+RS-(mindActivity (G.state ell) imagined+RI))-
      ((1-Real.exp (-G.data.activity.ν*ell))/P)*(Z-θ)| ≤
      Real.exp (-G.data.activity.ν*ell)*d0+
        2*dT*(1-Real.exp (-G.data.activity.ν*ell))+8*bx+dR := by
  have hs := G.activity_near_targetConv seen (fun t ht ↦ (hnoise t ht).1) ell ⟨hell,le_rfl⟩
  have hi := G.activity_near_targetConv imagined (fun t ht ↦ (hnoise t ht).2) ell ⟨hell,le_rfl⟩
  have hd := expConv_difference (ν := G.data.activity.ν)
    (x := mindActivity (G.state 0) seen) (y := mindActivity (G.state 0) imagined)
    (G.target_integrable seen hell) (G.target_integrable imagined hell)
  have hT : ∀ t ∈ Icc 0 ell,
      |(G.target seen t-G.target imagined t)-(targetS-targetI)| ≤ 2*dT := by
    intro t ht
    calc
      _ = |(G.target seen t-targetS)-(G.target imagined t-targetI)| := by congr 1; ring
      _ ≤ |G.target seen t-targetS|+|G.target imagined t-targetI| := abs_sub _ _
      _ ≤ _ := by linarith [(htarget t ht).1,(htarget t ht).2]
  have he := source_convolution_error G.data.activity.ν_pos hell
    ((G.target_integrable seen hell).sub (G.target_integrable imagined hell)) hinit hT
  rw [←hd,hcontrast] at he
  change |G.targetConv seen ell-G.targetConv imagined ell-
    (1-Real.exp (-G.data.activity.ν*ell))*((Z-θ)/P)| ≤ _ at he
  have hr := abs_add_le
    ((mindActivity (G.state ell) seen-G.targetConv seen ell)-
      (mindActivity (G.state ell) imagined-G.targetConv imagined ell))
    (G.targetConv seen ell-G.targetConv imagined ell-
      (1-Real.exp (-G.data.activity.ν*ell))*((Z-θ)/P))
  have hsi := (abs_sub
    (mindActivity (G.state ell) seen-G.targetConv seen ell)
    (mindActivity (G.state ell) imagined-G.targetConv imagined ell)).trans (add_le_add hs hi)
  have hall := (abs_add_le
    (((mindActivity (G.state ell) seen-G.targetConv seen ell)-
      (mindActivity (G.state ell) imagined-G.targetConv imagined ell))+
      (G.targetConv seen ell-G.targetConv imagined ell-
        (1-Real.exp (-G.data.activity.ν*ell))*((Z-θ)/P))) (RS-RI)).trans
      (add_le_add (hr.trans (add_le_add hsi he)) hvalue)
  convert hall.trans (show 2*bx+2*bx+(Real.exp (-G.data.activity.ν*ell)*d0+
    2*dT*(1-Real.exp (-G.data.activity.ν*ell)))+dR ≤
      Real.exp (-G.data.activity.ν*ell)*d0+2*dT*(1-Real.exp (-G.data.activity.ν*ell))+8*bx+dR by linarith) using 1
  congr 1
  ring

end
end MindFormal.A617Transaction
