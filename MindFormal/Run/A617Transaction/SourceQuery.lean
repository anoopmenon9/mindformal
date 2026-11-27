import MindFormal.Run.A617Transaction.SourceWindow
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory

/-- Query suppression is an output of I's complete target bound and
the original activity innovation. In particular the compensating context
is not kept at its examination activity in the source test. -/
theorem native_context_suppression {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]
    (G : PhysicalGlobalData N n V Λ) (context : Fin N) {H d b : ℝ}
    (htarget : ∀ t ∈ Icc 0 H,G.target context t ≤ d)
    (hnoise : ∀ t ∈ Icc 0 H,|G.driver t.toNNReal (.inr (.inl context))| ≤ b) :
    ∀ t ∈ Icc 0 H,mindActivity (G.state t) context ≤
      Real.exp (-G.data.activity.ν*t)*mindActivity (G.state 0) context+
        (1-Real.exp (-G.data.activity.ν*t))*d+2*b := by
  intro t ht
  have hn := G.activity_near_targetConv context hnoise t ht
  have hu := expConv_mono (x₀ := mindActivity (G.state 0) context)
    (x₀' := mindActivity (G.state 0) context) G.data.activity.ν_pos ht.1 le_rfl
    (G.target_integrable context ht.1)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ d) volume 0 t)
    (fun s hs ↦ htarget s ⟨hs.1,hs.2.trans ht.2⟩)
  rw [expConv_constant G.data.activity.ν_pos] at hu
  unfold PhysicalGlobalData.targetConv at hn
  linarith [(abs_le.mp hn).2]

/-- Full normalization certifies suppression from a question-cue lower
input and a context upper input. Every other member remains in the pool. -/
theorem query_normalized_zero {C : Type*} [Fintype C]
    (J : C → ℝ) (cue context : C) {σ g A B : ℝ}
    (hσ : 0 < σ) (hg : 0 ≤ g) (hJ : ∀ i,0 ≤ J i)
    (hc : J context ≤ A) (hq : B ≤ J cue) (hab : A ≤ g*(σ+B)) :
    normalizedTarget σ g J context=0 := by
  have hsum := Finset.single_le_sum (s:=Finset.univ) (f:=J)
    (fun j _ ↦ hJ j) (Finset.mem_univ cue)
  have hp := pool_pos σ J hσ hJ
  have hB : σ+B ≤ pool σ J := by unfold pool; linarith
  unfold normalizedTarget
  apply max_eq_right
  apply sub_nonpos.mpr
  apply (div_le_iff₀ hp).mpr
  exact hc.trans (hab.trans (mul_le_mul_of_nonneg_left hB hg))

/-- I's actual restarted target and its original innovation bound imply
decay of the compensating context. Once below the awareness threshold,
IV excludes that context at every actual native release in the window. -/
theorem native_context_window_suppression {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]
    (G : PhysicalGlobalData N n V Λ) (context : Fin N) {S H d b : ℝ}
    (hS : 0 ≤ S) (hb : 0 ≤ b)
    (htarget : ∀ t ∈ Icc 0 H,G.target context (S+t) ≤ d)
    (hnoise : ∀ t ∈ Icc 0 (S+H),|G.driver t.toNNReal (.inr (.inl context))| ≤ b) :
    ∀ t ∈ Icc 0 H,
      mindActivity (G.state (S+t)) context ≤
        Real.exp (-G.data.activity.ν*t)*mindActivity (G.state S) context+
          (1-Real.exp (-G.data.activity.ν*t))*d+4*b ∧
      (Real.exp (-G.data.activity.ν*t)*mindActivity (G.state S) context+
        (1-Real.exp (-G.data.activity.ν*t))*d+4*b < G.reads.awarenessBar →
        G.reads.guards true (G.realPath (S+t)) context < 0) := by
  intro t ht
  have hn := source_window_convolution G context hS ht.1 hb
    (fun s hs ↦ hnoise s ⟨hs.1,by linarith [hs.2,ht.2]⟩)
  have hint : IntervalIntegrable (fun s ↦ G.target context (S+s)) volume 0 t := by
    have hi := (G.target_integrable context (add_nonneg hS ht.1)).mono_set
      (show uIcc S (S+t) ⊆ uIcc 0 (S+t) by
        rw [uIcc_of_le (le_add_of_nonneg_right ht.1),uIcc_of_le (add_nonneg hS ht.1)]
        exact Icc_subset_Icc hS le_rfl)
    simpa only [sub_self,add_sub_cancel_left] using hi.comp_add_left S
  have hu := expConv_mono (x₀:=mindActivity (G.state S) context)
    (x₀':=mindActivity (G.state S) context) G.data.activity.ν_pos ht.1 le_rfl hint
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ d) volume 0 t)
    (fun s hs ↦ htarget s ⟨hs.1,hs.2.trans ht.2⟩)
  rw [expConv_constant G.data.activity.ν_pos] at hu
  have hx : mindActivity (G.state (S+t)) context ≤
      Real.exp (-G.data.activity.ν*t)*mindActivity (G.state S) context+
        (1-Real.exp (-G.data.activity.ν*t))*d+4*b := by
    linarith [(abs_le.mp hn).2]
  refine ⟨hx,fun hm ↦ ?_⟩
  change min (mindActivity (G.state (S+t)) context-G.reads.awarenessBar) _ < 0
  exact (min_le_left _ _).trans_lt (sub_neg.mpr (hx.trans_lt hm))

end
end MindFormal.A617Transaction
