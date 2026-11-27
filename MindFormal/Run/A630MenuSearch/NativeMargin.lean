import MindFormal.Run.A630MenuSearch.LocalReference
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Native margin adapters independent of any history-wide box certificate.
The deterministic score enclosure is an internal lemma; LocalReference.event
constructs it from the printed local coefficient holds. -/
namespace MindFormal.A630MenuSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}

theorem race_of_error (f : ℝ → Fin N → ℝ)
    (continuous : ∀ i, Continuous (fun t ↦ f t i)) {ω : Ω} {k : ℕ} {e rlo rhi : ℝ}
    (hr0 : 0 ≤ rlo)
    (hr : ((E.supportHistory ω).native H false).release k ∈ Icc rlo rhi)
    (enc : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
        f t i| ≤ e)
    (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (deadline : hitTime (fun t ↦ f t w) (E.mind.reads.actionBar + e) rhi H ≤ ↑(H : ℝ))
    (separation : ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      hitTime (fun t ↦ f t w) (E.mind.reads.actionBar + e) rhi H <
        hitTime (fun t ↦ f t j) (E.mind.reads.actionBar - e) rlo H) :
    ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false k ω = (t, Sum.inl w) ∧
      hitTime (fun t ↦ f t w) (E.mind.reads.actionBar - e) rlo H ≤ (t : WithTop ℝ) ∧
      (t : WithTop ℝ) ≤ hitTime (fun t ↦ f t w) (E.mind.reads.actionBar + e) rhi H := by
  let G := E.supportHistory ω
  let S := (G.native H false).search k
  obtain ⟨U,hU,htU,hqU,-⟩ := hitTime_attained (continuous w) deadline
  have hU0 : 0 ≤ U := hr0.trans (hr.1.trans (hr.2.trans htU.1))
  have qual : 0 ≤ G.reads.guards false (G.realPath U) w := by
    change 0 ≤ if E.mind.reads.outputs w then _ - E.mind.reads.actionBar else -1
    rw [ite_eq_left hw]
    change 0 ≤ (E.supportHistory ω).reads.scores false
      ((E.supportHistory ω).realPath U) w - E.mind.reads.actionBar
    have hh := (abs_le.mp (enc U ⟨hU0,htU.2⟩ w)).1
    linarith
  obtain ⟨t,j,hit,ht⟩ := native_qualified_by S ⟨hr.2.trans htU.1,htU.2⟩ w qual
  obtain ⟨hrt,htH,hq⟩ := S.attained t j hit
  have ht0 : 0 ≤ t := hr0.trans (hr.1.trans hrt)
  have hj : E.mind.reads.outputs j = true := by
    change 0 ≤ if E.mind.reads.outputs j then _ - E.mind.reads.actionBar else -1 at hq
    split_ifs at hq with h
    · exact h
    · norm_num at hq
  have low : hitTime (fun t ↦ f t j) (E.mind.reads.actionBar - e) rlo H ≤
      (t : WithTop ℝ) := by
    apply hitTime_le ⟨hr.1.trans hrt,htH⟩
    change 0 ≤ if E.mind.reads.outputs j then _ - E.mind.reads.actionBar else -1 at hq
    rw [ite_eq_left hj] at hq
    change 0 ≤ (E.supportHistory ω).reads.scores false
      ((E.supportHistory ω).realPath t) j - E.mind.reads.actionBar at hq
    have hh := (abs_le.mp (enc t ⟨ht0,htH⟩ j)).2
    linarith
  have high : (t : WithTop ℝ) ≤
      hitTime (fun t ↦ f t w) (E.mind.reads.actionBar + e) rhi H := by
    rw [hU]
    exact WithTop.coe_le_coe.mpr ht
  have hjw : j = w := by
    by_contra hn
    exact (separation j hn hj).not_ge (low.trans high)
  subst j
  exact ⟨t,⟨ht0,htH⟩,by rw [E.support_record_eq H false k ω,hit]; rfl,low,high⟩

theorem window_of_error (f : ℝ → Fin N → ℝ) (e : ℝ → Fin N → ℝ)
    {ω : Ω} {k : ℕ} {L U : ℝ} (w : Fin N)
    (he : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
        f t i| ≤ e t i)
    (hL : 0 ≤ L) (hLU : L ≤ U)
    (hr0 : 0 ≤ ((E.supportHistory ω).native H false).release k)
    (hrU : ((E.supportHistory ω).native H false).release k ≤ U) (hU : U ≤ H)
    (hw : E.mind.reads.outputs w = true)
    (before : ∀ t ∈ Icc (0 : ℝ) H,
      ((E.supportHistory ω).native H false).release k ≤ t → t < L →
      ∀ j, E.mind.reads.outputs j = true → f t j + e t j < E.mind.reads.actionBar)
    (qualifies : E.mind.reads.actionBar ≤ f U w - e U w)
    (dominates : ∀ t ∈ Icc L U, 0 ≤ t → ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      f t j + e t j < f t w - e t w) :
    ∃ t ∈ Icc L U, E.supportRecord H false k ω = (t, Sum.inl w) := by
  let G := E.supportHistory ω
  have guard : ∀ t j, G.reads.guards false (G.realPath t) j =
      if E.mind.reads.outputs j then G.reads.scores false (G.realPath t) j -
        E.mind.reads.actionBar else -1 := by intros; rfl
  obtain ⟨t, ht, hev⟩ := native_first_certificate ((G.native H false).search k) w hrU hU
    (fun t hrt htL j ↦ by
      rw [guard]
      split_ifs with hj
      · have htH : t ∈ Icc (0 : ℝ) H :=
          ⟨hr0.trans hrt, htL.le.trans (hLU.trans hU)⟩
        have hb := before t htH hrt htL j hj
        have hh := (abs_le.mp (he t htH j)).2
        linarith
      · norm_num)
    (by
      rw [guard, ite_eq_left hw]
      have hh := (abs_le.mp (he U ⟨hr0.trans hrU,hU⟩ w)).1
      linarith)
    (fun t ht j hj hq ↦ by
      have ht0 : 0 ≤ t := hL.trans ht.1
      have hjout : E.mind.reads.outputs j = true := by
        rw [guard] at hq
        split_ifs at hq with h
        · exact h
        · norm_num at hq
      have hd := dominates t ht ht0 j hj hjout
      have hew := (abs_le.mp (he t ⟨ht0,ht.2.trans hU⟩ w)).1
      have hej := (abs_le.mp (he t ⟨ht0,ht.2.trans hU⟩ j)).2
      have hscore : G.reads.scores false (G.realPath t) j <
          G.reads.scores false (G.realPath t) w := by linarith
      rw [guard, ite_eq_left hjout] at hq
      exact ⟨by rw [guard, ite_eq_left hw]; linarith, hscore⟩)
  exact ⟨t,ht,by rw [E.support_record_eq H false k ω,hev]; rfl⟩

theorem deferral_of_error (f : ℝ → Fin N → ℝ) (e : ℝ → Fin N → ℝ) {ω : Ω} {k : ℕ}
    (he : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
        f t i| ≤ e t i)
    (hr : 0 ≤ ((E.supportHistory ω).native H false).release k)
    (quiet : ∀ t ∈ Icc (((E.supportHistory ω).native H false).release k) H,
      ∀ j, E.mind.reads.outputs j = true → f t j + e t j < E.mind.reads.actionBar) :
    E.supportRecord H false k ω = emptyActionSlot (Fin N) := by
  have hn := native_deferral_certificate (((E.supportHistory ω).native H false).search k)
    (fun t ht j ↦ by
      change (if E.mind.reads.outputs j then
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) j -
          E.mind.reads.actionBar else -1) < 0
      split_ifs with hj
      · have hh := (abs_le.mp (he t ⟨hr.trans ht.1, ht.2⟩ j)).2
        have hq := quiet t ht j hj
        linarith
      · norm_num)
  rw [E.support_record_eq H false k ω,hn]
  rfl

end
end MindFormal.A630MenuSearch
