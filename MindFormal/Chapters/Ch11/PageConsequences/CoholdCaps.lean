import MindFormal.Chapters.Ch11.PageConsequences.Persistence
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- P1's quiet cohold window is started at its actual entering state. The
activity ceiling derives native quiet, including an entering pulse check;
complete continuing II then closes the relation cap. -/
theorem cohold_caps {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (hsat : P.saturated=false) (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (hreads : G.reads=(PageReductions.Flat.mind P).reads)
    (a h : ℝ≥0) {U X K0 K bx bw : ℝ}
    (hU : 0 ≤ U) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw) (hK : 0 ≤ K)
    (hbar : X < P.attention) (hX : 1-P.activity.g+2*bx ≤ X)
    (xstart : ∀ i,mindActivity (G.state a) i+2*bx ≤ X)
    (rstart : ∀ i,mindTrace (G.state a) i () ≤ X)
    (Wstart : ∀ i j,|mindRelation (G.state a) i j| ≤ K0)
    (noenter : G.pulse a=0)
    (input : ∀ t ∈ Ioc (a:ℝ) (a+h), ∀ i,G.input t i ≤ U)
    (nx : ∀ t ∈ Icc (a:ℝ) (a+h), ∀ i,
      |G.driver t.toNNReal (.inr (.inl i))-G.driver a (.inr (.inl i))| ≤ bx)
    (nW : ∀ t ∈ Icc (a:ℝ) (a+h), ∀ i j,
      |G.driver t.toNNReal (.inl (i,j))-G.driver a (.inl (i,j))| ≤ bw)
    (close : K0+P.gain*h*PageReductions.Query.force P U X K+bw < K) :
    ∀ t ∈ Icc (a:ℝ) (a+h), G.pulse t=0 ∧
      (∀ i,mindActivity (G.state t) i ≤ X ∧ mindTrace (G.state t) i () ≤ X) ∧
      (∀ i j,|mindRelation (G.state t) i j| < K) := by
  have hX0 : 0 < X := by linarith [P.activity.g_lt_one]
  have hx : ∀ t ∈ Icc (a:ℝ) (a+h), ∀ i, mindActivity (G.state t) i ≤ X := by
    intro t ht i
    have he := PageReductions.Query.activity_convolution_from G i a.coe_nonneg h.coe_nonneg hbx
      (fun s hs ↦ by simpa only [Real.toNNReal_coe] using nx s hs i)
      (t-a) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
    simp only [add_sub_cancel] at he
    have hi : IntervalIntegrable (fun s ↦ G.target i (a+s)) volume 0 (t-a) := by
      have hfull := G.target_integrable i (a.coe_nonneg.trans ht.1)
      have hsub := hfull.mono_set (by
        rw [uIcc_of_le ht.1,uIcc_of_le (a.coe_nonneg.trans ht.1)]
        exact Icc_subset_Icc a.coe_nonneg le_rfl)
      simpa only [sub_self] using hsub.comp_add_left a
    have hb := expConv_bounds G.data.activity.ν_pos (sub_nonneg.mpr ht.1)
      ((G.realPath a).property.1 i) hi
      (fun s _ ↦ (G.target_bounds i (a+s)).1) (fun s _ ↦ (G.target_bounds i (a+s)).2.le)
    have hg : G.data.activity.g=P.activity.g := by rw [hd]; rfl
    rw [hg] at hb
    change 0 ≤ expConv G.data.activity.ν (mindActivity (G.state a) i)
      (fun s ↦ G.target i (a+s)) (t-a) ∧
      expConv G.data.activity.ν (mindActivity (G.state a) i)
        (fun s ↦ G.target i (a+s)) (t-a) ≤
        max (mindActivity (G.state a) i) (1-P.activity.g) at hb
    have hm : max (mindActivity (G.state a) i) (1-P.activity.g) ≤ X-2*bx :=
      max_le (by linarith [xstart i]) (by linarith)
    linarith [(abs_le.mp he).2,hb.2]
  have hr : ∀ t ∈ Icc (a:ℝ) (a+h), ∀ i, mindTrace (G.state t) i () ≤ X := by
    intro t ht i
    exact G.trace_le_from a.coe_nonneg ht.1 le_rfl (fun j _ ↦ rstart j)
      (fun s hs j ↦ hx s ⟨hs.1,hs.2.trans ht.2⟩ j) i ()
  have quiet : ∀ t ∈ Icc (a:ℝ) (a+h), G.pulse t=0 := by
    intro t ht
    ext i
    rw [physicalGlobal_native_focus_field G (a+h) t ⟨a.coe_nonneg.trans ht.1,ht.2⟩ i]
    unfold nativeFocusPulse
    apply ite_eq_right
    rintro ⟨k,f,he,hft,htf⟩
    have hf := ((G.native (a+h) true).search k).attained f i he
    by_cases hfa : f < a
    · have haone := native_pulse_on_selected (G.native (a+h) true) he
        (t := a) ⟨hfa.le,by linarith [ht.1]⟩
      rw [← physicalGlobal_native_focus_field G (a+h) a
        ⟨a.coe_nonneg,by linarith [h.coe_nonneg]⟩ i,noenter] at haone
      norm_num at haone
    · have hcap := hx f ⟨le_of_not_gt hfa,hf.2.1⟩ i
      have hguard : G.reads.guards true (G.realPath f) i < 0 := by
        rw [hreads]
        change min (_-P.awareness) (mindActivity (G.state f) i-P.attention) < 0
        exact (min_le_right _ _).trans_lt (by linarith)
      exact not_lt_of_ge hf.2.2 hguard
  have hW := PageReductions.Query.relation_closed P hsat G hd a h
    hU hX0.le hK hbw Wstart hx hr input
    (fun t ht ↦ quiet t ⟨ht.1.le,ht.2⟩) nW close
  exact fun t ht ↦ ⟨quiet t ht,fun i ↦ ⟨hx t ht i,hr t ht i⟩,hW t ht⟩

end
end MindFormal.PageConsequences
