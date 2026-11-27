import MindFormal.Run.A695LogicPaper.TC7TraceBounds

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set

/-- A finite precise cue quench prepares the native activity and carried
trace read state. Both relaxation tails and the original activity driver
are charged, including the instruction row's residual trace. -/
theorem native_cue_endpoint (G : PhysicalGlobalData 6 1 Unit Unit)
    (cue : Fin 6) {a τ η δ b : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (hη : η∈Icc (0 : ℝ) (1/100)) (hδ : δ∈Icc (0 : ℝ) (1/1000))
    (hb : b∈Icc (0 : ℝ) (1/1000))
    (hg : G.data.activity.g=(1/100 : ℝ)) (hrate : 0<G.data.rate ())
    (hbox : ∀ s∈Icc a (a+τ),∀ i,G.x s i ≤ 2 ∧ mindTrace (G.state s) i () ≤ 2)
    (hnoise : ∀ s∈Icc (0 : ℝ) (a+τ),∀ i,
      |G.driver s.toNNReal (.inr (.inl i))| ≤ b)
    (hT : ∀ s∈Ioc a (a+τ),99/100-η ≤ G.target cue s ∧
      ∀ i,i≠cue → G.target i s=0)
    (hfastν : Real.exp (-G.data.activity.ν*(τ/2)) ≤ δ)
    (hfastLam : Real.exp (-G.data.rate ()*(τ/2)) ≤ δ) :
    (∀ i,|G.x (a+τ) i-(if i=cue then (99/100 : ℝ) else 0)| ≤ η+2*δ+4*b) ∧
    9/10 ≤ mindTrace (G.state (a+τ)) cue () ∧
    ∀ i,i≠cue → mindTrace (G.state (a+τ)) i () ≤ 4*δ+4*b := by
  have hn (s : ℝ) (hs : s∈Icc a (a+τ)) (i : Fin 6) :
      |G.driver s.toNNReal (.inr (.inl i))-
        G.driver a.toNNReal (.inr (.inl i))| ≤ 2*b := (abs_sub _ _).trans (by
    linarith [hnoise s ⟨ha.trans hs.1,hs.2⟩ i,hnoise a ⟨ha,by linarith⟩ i])
  have hrelax (s : ℝ) (hs : s∈Icc (a+τ/2) (a+τ)) :
      Real.exp (-G.data.activity.ν*(s-a)) ≤ δ :=
    (Real.exp_le_exp.mpr (by nlinarith [G.data.activity.ν_pos,hs.1])).trans hfastν
  have hcueLower (s : ℝ) (hs : s∈Icc (a+τ/2) (a+τ)) :
      99/100-η-2*δ-4*b ≤ G.x s cue := by
    have hsa : a ≤ s := by linarith [hs.1]
    have h := (G.activity_from_bounds cue ha hsa (lo:=99/100-η) (hi:=1)
      (by linarith [hη.2]) (by norm_num) (by linarith [hη.1])
      (by positivity [hb.1])
      (fun z hz ↦ ⟨(hT z ⟨hz.1,hz.2.trans hs.2⟩).1,by
        linarith [(G.target_bounds cue z).2,G.data.activity.g_pos]⟩)
      (fun z hz ↦ hn z ⟨hz.1,hz.2.trans hs.2⟩ cue)).1
    have he0 := (Real.exp_pos (-G.data.activity.ν*(s-a))).le
    have hx0 : 0 ≤ mindActivity (G.state a) cue := (G.realPath a).property.1 cue
    have hcost := mul_le_mul_of_nonneg_right
      (show (99/100 : ℝ)-η ≤ 1 by linarith [hη.1]) he0
    dsimp only [referenceActivity] at h
    change 99/100-η-2*δ-4*b ≤ mindActivity (G.state s) cue
    nlinarith [hrelax s hs,mul_nonneg hx0 he0,hδ.1]
  have hfull : Real.exp (-G.data.activity.ν*τ) ≤ δ := by
    have h := hrelax (a+τ) ⟨by linarith,le_rfl⟩
    simpa only [add_sub_cancel_left] using h
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases hi : i=cue
    · subst i
      rw [ite_eq_left rfl,abs_le]
      have hu := (G.activity_from_bounds cue ha (le_add_of_nonneg_right hτ)
        (lo:=0) (hi:=99/100) le_rfl (by norm_num) (by norm_num)
        (by positivity [hb.1]) (fun s _ ↦ ⟨(G.target_bounds cue s).1,by
          have h := (G.target_bounds cue s).2
          rw [hg] at h
          linarith⟩)
        (fun s hs ↦ hn s hs cue)).2
      have he0 := (Real.exp_pos (-G.data.activity.ν*τ)).le
      have hs0 := (hbox a ⟨le_rfl,by linarith⟩ cue).1
      change mindActivity (G.state a) cue ≤ 2 at hs0
      simp only [referenceActivity,add_sub_cancel_left] at hu
      change -(η+2*δ+4*b) ≤ mindActivity (G.state (a+τ)) cue-99/100 ∧
        mindActivity (G.state (a+τ)) cue-99/100 ≤ η+2*δ+4*b
      have hlo := hcueLower (a+τ) ⟨by linarith,le_rfl⟩
      change 99/100-η-2*δ-4*b ≤ mindActivity (G.state (a+τ)) cue at hlo
      constructor
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_right hs0 he0,hη.1]
    · have hxn : 0 ≤ G.x (a+τ) i := (G.realPath (a+τ)).property.1 i
      rw [ite_eq_right hi,sub_zero,abs_of_nonneg hxn]
      have hu := (G.activity_from_bounds i ha (le_add_of_nonneg_right hτ)
        (lo:=0) (hi:=0) le_rfl le_rfl le_rfl (by positivity [hb.1])
        (fun s hs ↦ by rw [(hT s hs).2 i hi]; exact ⟨le_rfl,le_rfl⟩)
        (fun s hs ↦ hn s hs i)).2
      have hs0 := (hbox a ⟨le_rfl,by linarith⟩ i).1
      change mindActivity (G.state a) i ≤ 2 at hs0
      have he0 := (Real.exp_pos (-G.data.activity.ν*τ)).le
      simp only [referenceActivity,add_sub_cancel_left,sub_zero,zero_add] at hu
      change mindActivity (G.state (a+τ)) i ≤ η+2*δ+4*b
      nlinarith [mul_le_mul_of_nonneg_right hs0 he0,hη.1]
  · have hlower := native_trace_from_bounds G cue ()
      (show 0 ≤ a+τ/2 by linarith) (show 0 ≤ τ/2 by linarith) hrate
      (lo:=99/100-η-2*δ-4*b) (hi:=2) (fun s hs ↦
        ⟨hcueLower s ⟨hs.1,by linarith [hs.2]⟩,
          (hbox s ⟨by linarith [hs.1],by linarith [hs.2]⟩ cue).1⟩)
    rw [show a+τ/2+τ/2=a+τ by ring] at hlower
    have hr0 : 0 ≤ mindTrace (G.state (a+τ/2)) cue () :=
      (G.realPath (a+τ/2)).property.2 cue ()
    have he0 := (Real.exp_pos (-G.data.rate ()*(τ/2))).le
    have hlow0 : 0 ≤ (99/100 : ℝ)-η-2*δ-4*b := by
      linarith [hη.2,hδ.2,hb.2]
    have hlow1 : (99/100 : ℝ)-η-2*δ-4*b ≤ 1 := by
      linarith [hη.1,hδ.1,hb.1]
    have hcost := mul_le_mul_of_nonneg_right hlow1 he0
    nlinarith [hlower.1,mul_nonneg hr0 he0,hη.2,hδ.2,hb.2]
  · intro i hi
    have h := native_quiet_trace_tail G i () ha hτ hb.1 (by norm_num)
      hrate (fun s hs ↦ hbox s hs i) (fun s hs ↦ (hT s hs).2 i hi)
      (fun s hs ↦ hnoise s hs i)
    linarith

end
end MindFormal.A695LogicPaper.TC7
