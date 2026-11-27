import MindFormal.Run.A617Transaction.SourceTest
import MindFormal.Tools.A595Carried.ConvolutionRestart
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

/-- A read after acquisition retains the entering activity and all earlier
I forcing. A global original-driver excursion gives a four-b bound on
the restarted convolution; no fresh independent driver is substituted. -/
theorem source_window_convolution (G : PhysicalGlobalData N n V Λ) (i : Fin N)
    {S ell b : ℝ} (hS : 0 ≤ S) (hell : 0 ≤ ell) (hb : 0 ≤ b)
    (hn : ∀ t ∈ Icc 0 (S+ell),|G.driver t.toNNReal (.inr (.inl i))| ≤ b) :
    |mindActivity (G.state (S+ell)) i-
      expConv G.data.activity.ν (mindActivity (G.state S) i) (fun t ↦ G.target i (S+t)) ell| ≤ 4*b := by
  have hi := G.target_integrable i (add_nonneg hS hell)
  have hia := hi.mono_set (by
    rw [uIcc_of_le hS,uIcc_of_le (add_nonneg hS hell)]
    exact Icc_subset_Icc le_rfl (le_add_of_nonneg_right hell))
  have hiat := hi.mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_right hell),uIcc_of_le (add_nonneg hS hell)]
    exact Icc_subset_Icc hS le_rfl)
  have h0 := G.activity_near_targetConv i hn S ⟨hS,le_add_of_nonneg_right hell⟩
  have h1 := G.activity_near_targetConv i hn (S+ell) ⟨add_nonneg hS hell,le_rfl⟩
  have he := A595Carried.expConv_restart (ν:=G.data.activity.ν)
    (x:=mindActivity (G.state 0) i) (G.target i) hia hiat
  have hdiff : expConv G.data.activity.ν (G.targetConv i S) (fun t ↦ G.target i (S+t)) ell-
      expConv G.data.activity.ν (mindActivity (G.state S) i) (fun t ↦ G.target i (S+t)) ell=
      Real.exp (-G.data.activity.ν*ell)*(G.targetConv i S-mindActivity (G.state S) i) := by
    unfold expConv
    ring
  have hE : Real.exp (-G.data.activity.ν*ell) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [G.data.activity.ν_pos])
  have h2 : |expConv G.data.activity.ν (G.targetConv i S) (fun t ↦ G.target i (S+t)) ell-
      expConv G.data.activity.ν (mindActivity (G.state S) i) (fun t ↦ G.target i (S+t)) ell| ≤ 2*b := by
    rw [hdiff,abs_mul,abs_of_pos (Real.exp_pos _),abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le).trans
      (by nlinarith)
  change |mindActivity (G.state (S+ell)) i-
    expConv G.data.activity.ν (mindActivity (G.state 0) i) (G.target i) (S+ell)| ≤ _ at h1
  rw [he] at h1
  change |mindActivity (G.state (S+ell)) i-
    expConv G.data.activity.ν (G.targetConv i S) (fun t ↦ G.target i (S+t)) ell| ≤ 2*b at h1
  exact (abs_sub_le _
    (expConv G.data.activity.ν (G.targetConv i S) (fun t ↦ G.target i (S+t)) ell) _).trans
      (by linarith only [h1,h2])

/-- Complete S5--S6 on a finite query window after the acquisition phase.
The eight-b term includes both pre-window original innovation errors. -/
theorem source_native_window_error (G : PhysicalGlobalData N n V Λ) (seen imagined : Fin N)
    {S ell P Z θ d0 dT bx dR : ℝ} (hS : 0 ≤ S) (hell : 0 ≤ ell) (hb : 0 ≤ bx)
    (hinit : |mindActivity (G.state S) seen-mindActivity (G.state S) imagined| ≤ d0)
    (targetS targetI : ℝ) (hcontrast : targetS-targetI=(Z-θ)/P)
    (htarget : ∀ t ∈ Icc 0 ell,
      |G.target seen (S+t)-targetS| ≤ dT ∧ |G.target imagined (S+t)-targetI| ≤ dT)
    (hnoise : ∀ t ∈ Icc 0 (S+ell),
      |G.driver t.toNNReal (.inr (.inl seen))| ≤ bx ∧
      |G.driver t.toNNReal (.inr (.inl imagined))| ≤ bx)
    (RS RI : ℝ) (hvalue : |RS-RI| ≤ dR) :
    |(mindActivity (G.state (S+ell)) seen+RS-(mindActivity (G.state (S+ell)) imagined+RI))-
      ((1-Real.exp (-G.data.activity.ν*ell))/P)*(Z-θ)| ≤
      Real.exp (-G.data.activity.ν*ell)*d0+
        2*dT*(1-Real.exp (-G.data.activity.ν*ell))+8*bx+dR := by
  have hs := source_window_convolution G seen hS hell hb (fun t ht ↦ (hnoise t ht).1)
  have hi := source_window_convolution G imagined hS hell hb (fun t ht ↦ (hnoise t ht).2)
  have hfull := add_nonneg hS hell
  have hint (i : Fin N) : IntervalIntegrable (fun t ↦ G.target i (S+t)) volume 0 ell := by
    have h := (G.target_integrable i hfull).mono_set (show uIcc S (S+ell) ⊆ uIcc 0 (S+ell) by
      rw [uIcc_of_le (le_add_of_nonneg_right hell),uIcc_of_le hfull]
      exact Icc_subset_Icc hS le_rfl)
    simpa only [sub_self,add_sub_cancel_left] using h.comp_add_left S
  have hd := expConv_difference (ν:=G.data.activity.ν)
    (x:=mindActivity (G.state S) seen) (y:=mindActivity (G.state S) imagined)
    (hint seen) (hint imagined)
  have ht : ∀ t ∈ Icc 0 ell,
      |(G.target seen (S+t)-G.target imagined (S+t))-(targetS-targetI)| ≤ 2*dT := by
    intro t ht
    calc
      _ = |(G.target seen (S+t)-targetS)-(G.target imagined (S+t)-targetI)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by linarith [(htarget t ht).1,(htarget t ht).2]
  have hc := source_convolution_error G.data.activity.ν_pos hell
    ((hint seen).sub (hint imagined)) hinit ht
  rw [←hd,hcontrast] at hc
  have hsi := (abs_sub
    (mindActivity (G.state (S+ell)) seen-
      expConv G.data.activity.ν (mindActivity (G.state S) seen) (fun t ↦ G.target seen (S+t)) ell)
    (mindActivity (G.state (S+ell)) imagined-
      expConv G.data.activity.ν (mindActivity (G.state S) imagined) (fun t ↦ G.target imagined (S+t)) ell)).trans
      (add_le_add hs hi)
  have hh := (abs_add_le _ (RS-RI)).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hsi hc)) hvalue)
  convert hh using 1 <;> congr 1 <;> ring

end
end MindFormal.A617Transaction
