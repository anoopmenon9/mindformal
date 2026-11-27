import MindFormal.Run.A695GamesRoles.ActivityFilter
import MindFormal.Tools.A595Carried.ConvolutionRestart

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory CountableContinuationRepair
variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

theorem activity_window_convolution (G : SharpPath N n V Λ) (i : Fin N)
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


/-- Local settling retains the entering activity and the complete original
innovation accumulated before the cut. -/
theorem activity_constant_window (G : SharpPath N n V Λ) (i : Fin N)
    {S ell noise error q : ℝ} (hS : 0 ≤ S) (hell : 0 ≤ ell)
    (hnon : 0 ≤ noise) (he : 0 ≤ error)
    (hn : ∀ t ∈ Icc 0 (S+ell),|G.driver t.toNNReal (.inr (.inl i))| ≤ noise)
    (hx : |mindActivity (G.state S) i-q| ≤ 2)
    (hT : ∀ t ∈ Icc S (S+ell),|G.target i t-q| ≤ error) :
    |mindActivity (G.state (S+ell)) i-q| ≤
      2*Real.exp (-G.data.activity.ν*ell)+4*noise+error := by
  have hw := activity_window_convolution G i hS hell hnon hn
  have hint : IntervalIntegrable (fun t ↦ G.target i (S+t)) volume 0 ell := by
    have hi := (G.target_integrable i (add_nonneg hS hell)).mono_set (by
      rw [uIcc_of_le (le_add_of_nonneg_right hell),uIcc_of_le (add_nonneg hS hell)]
      exact Icc_subset_Icc hS le_rfl)
    simpa only [sub_self,add_sub_cancel_left] using hi.comp_add_left S
  have hc := filter_uniform_error G.data.activity.ν_pos hell he hint intervalIntegrable_const
    (show |mindActivity (G.state S) i-mindActivity (G.state S) i| ≤ 0 by simp)
    (fun t ht ↦ hT (S+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hconst : |expConv G.data.activity.ν (mindActivity (G.state S) i) (fun _ ↦ q) ell-q| ≤
      2*Real.exp (-G.data.activity.ν*ell) := by
    rw [A617Judgment.Episodes.expConv_const G.data.activity.ν_pos]
    simp only [A617Judgment.Episodes.firstTail]
    have heq : Real.exp (-G.data.activity.ν*ell)*mindActivity (G.state S) i+
        q*(1-Real.exp (-G.data.activity.ν*ell))-q=
        Real.exp (-G.data.activity.ν*ell)*(mindActivity (G.state S) i-q) := by ring
    rw [heq,abs_mul,abs_of_pos (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left hx (Real.exp_pos (-G.data.activity.ν*ell)).le]
  have h1 := (abs_sub_le
    (expConv G.data.activity.ν (mindActivity (G.state S) i) (fun t ↦ G.target i (S+t)) ell)
    (expConv G.data.activity.ν (mindActivity (G.state S) i) (fun _ ↦ q) ell) q).trans
      (add_le_add hc hconst)
  have h2 := (abs_sub_le (mindActivity (G.state (S+ell)) i)
    (expConv G.data.activity.ν (mindActivity (G.state S) i) (fun t ↦ G.target i (S+t)) ell) q).trans
      (add_le_add hw h1)
  linarith

theorem activity_constant_window_open (G : SharpPath N n V Λ) (i : Fin N)
    {S ell noise error q : ℝ} (hS : 0 ≤ S) (hell : 0 ≤ ell)
    (hnon : 0 ≤ noise) (he : 0 ≤ error)
    (hn : ∀ t ∈ Icc 0 (S+ell),|G.driver t.toNNReal (.inr (.inl i))| ≤ noise)
    (hx : |mindActivity (G.state S) i-q| ≤ 2)
    (hT : ∀ t ∈ Ioo S (S+ell),|G.target i t-q| ≤ error) :
    |mindActivity (G.state (S+ell)) i-q| ≤
      2*Real.exp (-G.data.activity.ν*ell)+4*noise+error := by
  have hw := activity_window_convolution G i hS hell hnon hn
  have hint : IntervalIntegrable (fun t ↦ G.target i (S+t)) volume 0 ell := by
    have hi := (G.target_integrable i (add_nonneg hS hell)).mono_set (by
      rw [uIcc_of_le (le_add_of_nonneg_right hell),uIcc_of_le (add_nonneg hS hell)]
      exact Icc_subset_Icc hS le_rfl)
    simpa only [sub_self,add_sub_cancel_left] using hi.comp_add_left S
  have hc := filter_uniform_error_open G.data.activity.ν_pos hell he hint intervalIntegrable_const
    (show |mindActivity (G.state S) i-mindActivity (G.state S) i| ≤ 0 by simp)
    (fun t ht ↦ hT (S+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hconst : |expConv G.data.activity.ν (mindActivity (G.state S) i) (fun _ ↦ q) ell-q| ≤
      2*Real.exp (-G.data.activity.ν*ell) := by
    rw [A617Judgment.Episodes.expConv_const G.data.activity.ν_pos]
    simp only [A617Judgment.Episodes.firstTail]
    have heq : Real.exp (-G.data.activity.ν*ell)*mindActivity (G.state S) i+
        q*(1-Real.exp (-G.data.activity.ν*ell))-q=
        Real.exp (-G.data.activity.ν*ell)*(mindActivity (G.state S) i-q) := by ring
    rw [heq,abs_mul,abs_of_pos (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left hx (Real.exp_pos (-G.data.activity.ν*ell)).le]
  have h1 := (abs_sub_le
    (expConv G.data.activity.ν (mindActivity (G.state S) i) (fun t ↦ G.target i (S+t)) ell)
    (expConv G.data.activity.ν (mindActivity (G.state S) i) (fun _ ↦ q) ell) q).trans
      (add_le_add hc hconst)
  have h2 := (abs_sub_le (mindActivity (G.state (S+ell)) i)
    (expConv G.data.activity.ν (mindActivity (G.state S) i) (fun t ↦ G.target i (S+t)) ell) q).trans
      (add_le_add hw h1)
  linarith

/-- A constant target comparison retaining an arbitrary entering error. -/
theorem activity_window_error (G : SharpPath N n V Λ) (i : Fin N)
    {S ell noise error q d : ℝ} (hS : 0 ≤ S) (hell : 0 ≤ ell)
    (hnon : 0 ≤ noise) (he : 0 ≤ error)
    (hn : ∀ t ∈ Icc 0 (S+ell),|G.driver t.toNNReal (.inr (.inl i))| ≤ noise)
    (hx : |mindActivity (G.state S) i-q| ≤ d)
    (hT : ∀ t ∈ Icc S (S+ell),|G.target i t-q| ≤ error) :
    |mindActivity (G.state (S+ell)) i-q| ≤ d+error+4*noise := by
  have hw := activity_window_convolution G i hS hell hnon hn
  have hint : IntervalIntegrable (fun t ↦ G.target i (S+t)) volume 0 ell := by
    have hi := (G.target_integrable i (add_nonneg hS hell)).mono_set (by
      rw [uIcc_of_le (le_add_of_nonneg_right hell),uIcc_of_le (add_nonneg hS hell)]
      exact Icc_subset_Icc hS le_rfl)
    simpa only [sub_self,add_sub_cancel_left] using hi.comp_add_left S
  have hc := filter_uniform_error G.data.activity.ν_pos hell he hint intervalIntegrable_const hx
    (fun t ht ↦ hT (S+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  rw [RetellingSeparation.expConv_constant G.data.activity.ν_pos] at hc
  have hh := (abs_sub_le (mindActivity (G.state (S+ell)) i)
    (expConv G.data.activity.ν (mindActivity (G.state S) i) (fun t ↦ G.target i (S+t)) ell) q).trans
      (add_le_add hw hc)
  linarith

end
end MindFormal.A695GamesRoles
