import MindFormal.Chapters.Ch13.Transfer
import MindFormal.Chapters.Ch13.ProspectMenus
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.Prospect
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- The source's uniform complete-pool allowance follows from the sharper
shared comparison allowance, retaining every support error. -/
theorem uniform_target_bill {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (z d : Fin N → ℝ) (hz : ∀ i, 0 ≤ z i) (hd : ∀ i, 0 ≤ d i) (i : Fin N) :
    0 ≤ comparisonTargetError σ z d i ∧
    comparisonTargetError σ z d i ≤ (d i+∑ j, d j)/σ := by
  have hp := pool_pos σ z hσ hz
  have hl := comparisonPool_pos hσ z d
  have hs : 0 ≤ ∑ j, d j := Finset.sum_nonneg (fun j _ ↦ hd j)
  have hshare : z i/pool σ z ≤ 1 := by
    apply (div_le_one hp).mpr
    have := Finset.single_le_sum (f := z) (fun j _ ↦ hz j) (Finset.mem_univ i)
    dsimp [pool]; linarith
  have hnum : 0 ≤ d i+z i/pool σ z*∑ j,d j :=
    add_nonneg (hd i) (mul_nonneg (div_nonneg (hz i) hp.le) hs)
  have hsmall : σ ≤ comparisonPool σ z d := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ ↦ le_max_right _ _))
  refine ⟨div_nonneg hnum hl.le,?_⟩
  unfold comparisonTargetError
  calc
    _ ≤ (d i+∑ j,d j)/comparisonPool σ z d :=
      div_le_div_of_nonneg_right (by nlinarith) hl.le
    _ ≤ _ := div_le_div_of_nonneg_left (add_nonneg (hd i) hs) hσ hsmall

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- PT1.13--15 from the existing primitive coefficient interfaces. The
uniform error is derived, including the full value bank, all native focus
modes and every returned input history. No score enclosure on a run, native
choice or conditional probability is a premise. -/
theorem moving_prospect_transfer {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : OwnBox E H) (C : LoadComparison B) (R : OutputComparison C)
    (keep : Fin N → Bool)
    (hH : H ≤ E.horizon) (hcell : C.cells=1) (hstart : ∀ i, keep i=true → C.start i=0)
    (ex0 dT ev0 L bridge : ℝ) (hex : 0 ≤ ex0) (hdT : 0 ≤ dT)
    (hev : 0 ≤ ev0) (hL : 0 ≤ L) (hbridge : 0 ≤ bridge)
    (hbx : 0 ≤ B.ϖx) (hbv : 0 ≤ B.ϖv)
    (h_enter : ∀ i, keep i=true → C.startError i ≤ ex0)
    (h_errors : ∀ i, 0 ≤ C.error 0 i)
    (h_support : ∀ i, keep i=true → (C.error 0 i+∑ j,C.error 0 j)/E.mind.activity.σ ≤ dT)
    (h_value : ∀ i, keep i=true → ∀ b a, R.initialError i b a ≤ ev0)
    (h_activity_read : ∀ i, keep i=true → R.activityModulus i ≤ 1)
    (h_value_read : ∀ i, keep i=true → (∑ b, ∑ a, R.valueModulus i b a) ≤ L)
    (score : Fin N → ℝ) (offset χ : ℝ)
    (h_encoding : ∀ i, keep i=true → ∀ t ∈ Icc (0 : ℝ) H,
      |physicalReadReal E.mind.reads.output (C.reference i t) (R.value i)-
        (C.reference i t+offset+χ*score i)| ≤ bridge)
    (h_outside : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
      ∀ j, E.mind.reads.outputs j=true → keep j=false →
        E.mind.reads.scores false s j<E.mind.reads.actionBar)
    (w : Fin N) (hw : E.mind.reads.outputs w=true) (hkw : keep w=true)
    (h_margin : ∀ i, keep i=true → ex0+dT+4*B.ϖx+L*(ev0+B.Kv*H+B.ϖv)+bridge <
      E.mind.reads.actionBar-(offset+χ*score i))
    (h_deadline : E.mind.reads.actionBar-(offset+χ*score w)+
      (ex0+dT+4*B.ϖx+L*(ev0+B.Kv*H+B.ϖv)+bridge) ≤
      referenceActivity E.mind.activity.ν
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) w) 0 H)
    (h_pairs : ∀ j, j ≠ w → E.mind.reads.outputs j=true → keep j=true →
      0 < normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) j →
      (E.mind.reads.actionBar-(offset+χ*score w)+
        (ex0+dT+4*B.ϖx+L*(ev0+B.Kv*H+B.ϖv)+bridge))*
          normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) j <
      (E.mind.reads.actionBar-(offset+χ*score j)-
        (ex0+dT+4*B.ϖx+L*(ev0+B.Kv*H+B.ϖv)+bridge))*
          normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) w) :
    1-B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc (0:ℝ) H, E.supportRecord H false 0 ω=(t,Sum.inl w)} := by
  let Ex := ex0+dT+4*B.ϖx
  let Ev := ev0+B.Kv*H+B.ϖv
  let err := Ex+L*Ev+bridge
  let target := normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0)
  let need := fun i ↦ E.mind.reads.actionBar-(offset+χ*score i)
  have hEx : 0 ≤ Ex := by dsimp [Ex]; positivity
  have hEv : 0 ≤ Ev := add_nonneg (add_nonneg hev (mul_nonneg B.Kv_nonneg H.coe_nonneg)) hbv
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hlast : C.cut 1=H := by simpa [hcell] using C.last
  have href (i : Fin N) (hki : keep i=true) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
      C.reference i t=referenceActivity E.mind.activity.ν (target i) 0 t := by
    simp [LoadComparison.reference,piecewiseComparison,hcell,hstart i hki,comparisonWeight,
      C.first,hlast,min_eq_left ht.2,min_eq_right ht.1,referenceActivity,target]
    ring
  have hact (i : Fin N) (hki : keep i=true) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) : C.activityError i t ≤ Ex := by
    have he : Real.exp (-E.mind.activity.ν*t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [E.mind.activity.ν_pos,ht.1])
    have he0 := (Real.exp_pos (-E.mind.activity.ν*t)).le
    have hd := uniform_target_bill E.mind.activity.σ_pos (C.load 0) (C.error 0)
      (C.load_nonneg 0) h_errors i
    have hd' := hd.2.trans (h_support i hki)
    have h₁ : Real.exp (-E.mind.activity.ν*t)*C.startError i ≤ ex0 := by
      have hh := mul_le_mul_of_nonneg_left (h_enter i hki) he0
      nlinarith
    have h₂ : (1-Real.exp (-E.mind.activity.ν*t))*
        comparisonTargetError E.mind.activity.σ (C.load 0) (C.error 0) i ≤ dT := by
      nlinarith
    dsimp [LoadComparison.activityError]
    simp only [hcell,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    simp only [comparisonWeight,C.first,hlast,min_eq_left ht.2,min_eq_right ht.1,
      sub_self,sub_zero,mul_zero,Real.exp_zero]
    dsimp [Ex]
    linarith [B.allowance_x i]
  obtain ⟨good,hgm,hsub,hm,hg⟩ := B.event hH
  apply hm.trans
  let := E.ground.probability
  apply measureReal_mono (h₂ := by finiteness)
  intro ω hω
  let G := E.supportHistory ω
  have hbox := fun t ht ↦ ((hg ω hω).2 t ht).1
  have hnoise := fun t ht c ↦ (((hg ω hω).2 t ht).2 c).le
  have hscore : ∀ t ∈ Icc (0:ℝ) H, ∀ i, keep i=true →
      |G.reads.scores false (G.realPath t) i-
        (referenceActivity E.mind.activity.ν (target i) 0 t+E.mind.reads.actionBar-need i)| ≤ err := by
    intro t ht i hki
    have hx := (C.path_error (hg ω hω).1 (hsub hω) hbox hnoise ht i).trans (hact i hki t ht)
    have hv : ∀ b a, |G.v t i b a-R.value i b a| ≤ Ev := by
      intro b a
      have hh := (LoadComparison.writer_ranges (hg ω hω).1 (hsub hω) hbox hnoise ht).2 i b a
      change |G.v t i b a-mindValue (E.start.state ω).val i b a| ≤
        B.Kv*t+B.allowance (.inr (.inr (.inl (i,b,a)))) at hh
      have hi := R.initial _ (B.start_mem ω (hsub hω)) i b a
      have ht' := mul_le_mul_of_nonneg_left ht.2 B.Kv_nonneg
      have hb := B.allowance_v i b a
      have ha := abs_sub_le (G.v t i b a) (mindValue (E.start.state ω).val i b a) (R.value i b a)
      dsimp [Ev]
      exact ha.trans (by linarith [h_value i hki b a])
    have hr := R.read_bound _ (B.start_mem ω (hsub hω)) (G.realPath t) (hbox t ht) t ht i
    have hr' : |G.reads.scores false (G.realPath t) i-R.score t i| ≤ Ex+L*Ev := by
      apply hr.trans
      change R.activityModulus i*|G.x t i-C.reference i t|+
        (∑ b, ∑ a, R.valueModulus i b a*|G.v t i b a-R.value i b a|) ≤ Ex+L*Ev
      have hx' := mul_le_mul_of_nonneg_left hx (R.activity_nonneg i)
      have hv' := Finset.sum_le_sum (s := Finset.univ) fun b _ ↦
        Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
          mul_le_mul_of_nonneg_left (hv b a) (R.value_nonneg i b a)
      simp only [← Finset.sum_mul] at hv'
      have hv'' := mul_le_mul_of_nonneg_right (h_value_read i hki) hEv
      have hx'' := mul_le_mul_of_nonneg_right (h_activity_read i hki) hEx
      linarith
    have hs := abs_sub_le (G.reads.scores false (G.realPath t) i) (R.score t i)
      (referenceActivity E.mind.activity.ν (target i) 0 t+offset+χ*score i)
    have hbe : |R.score t i-(referenceActivity E.mind.activity.ν (target i) 0 t+offset+χ*score i)| ≤ bridge := by
      simpa only [OutputComparison.score,href i hki t ht] using h_encoding i hki t ht
    have heq : referenceActivity E.mind.activity.ν (target i) 0 t+E.mind.reads.actionBar-need i=
        referenceActivity E.mind.activity.ν (target i) 0 t+offset+χ*score i := by dsimp [need]; ring
    rw [heq]
    exact hs.trans (by dsimp [err]; linarith)
  let S := (G.native H false).search 0
  have hrelease : (G.native H false).release 0=0 := NativeSchedule.initial_release _
  let S₀ := S.reindex rfl rfl hrelease
  obtain ⟨t,ht,hit⟩ := finite_inner_on_menu E.mind.reads.outputs keep E.mind.reads.actionBar
    E.mind.activity.ν H err target need _ S₀ E.mind.activity.ν_pos H.coe_nonneg herr
    h_margin hscore
    (fun t ht j hj hk ↦ h_outside _ (B.start_mem ω (hsub hω)) (G.realPath t)
      (hbox t ht) j hj hk) w hw hkw h_deadline h_pairs
  have hit' : S.event=some (t,w) := (S.reindex_event rfl rfl hrelease).symm.trans hit
  exact ⟨t,ht,by rw [E.support_record_eq H false 0 ω,hit']; rfl⟩

end
end MindFormal.Prospect
