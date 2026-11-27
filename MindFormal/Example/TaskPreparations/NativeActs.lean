import MindFormal.Run.SupportRecords
import MindFormal.Run.NativeRecordSpace
import MindFormal.Example.TaskPreparations.Tables
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The finite task outcomes are retained native records. All output
competitors enter the search; release comparisons use the current score. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : StateExperiment Ω N 2 Unit Unit (Coord N))

theorem first_act_excluding_rivals (ω : Ω) (H : ℝ≥0) (w : Fin N)
    (hw : E.mind.reads.outputs w = true)
    (hqual : E.mind.reads.actionBar ≤
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath H) w)
    (hrivals : ∀ t ∈ Icc (0 : ℝ) H, ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) j <
        E.mind.reads.actionBar) :
    ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl w) := by
  let G := E.supportHistory ω
  have guard (t : ℝ) (j : Fin N) : G.reads.guards false (G.realPath t) j =
      if E.mind.reads.outputs j then G.reads.scores false (G.realPath t) j -
        E.mind.reads.actionBar else -1 := rfl
  obtain ⟨t, ht, he⟩ := native_first_certificate ((G.native H false).search 0) w
    (L := 0) (U := H) (by rw [(G.native H false).initial_release]; exact H.coe_nonneg)
    le_rfl (fun s hs hlt j ↦ by
      rw [(G.native H false).initial_release] at hs
      linarith) (by rw [guard, ite_eq_left hw]; exact sub_nonneg.mpr hqual)
    (by
      intro s hs j hj hq
      rw [guard] at hq
      split_ifs at hq with ho
      · exact False.elim ((not_le_of_gt (hrivals s hs j hj ho)) (sub_nonneg.mp hq))
      · norm_num at hq)
  exact ⟨t, ht, by rw [E.support_record_eq, he]; rfl⟩

/-- At an actual release a qualifying strict maximum fires immediately.
Crossings in the preceding lockout interval play no role. -/
theorem act_at_release (ω : Ω) (H : ℝ≥0) (k : ℕ) (r : ℝ) (w : Fin N)
    (hr : ((E.supportHistory ω).native H false).release k = r) (hrH : r ≤ H)
    (hw : E.mind.reads.outputs w = true)
    (hqual : E.mind.reads.actionBar ≤
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) w)
    (hmax : ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) j <
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) w) :
    E.supportRecord H false k ω = (r, Sum.inl w) := by
  let G := E.supportHistory ω
  have guard (t : ℝ) (j : Fin N) : G.reads.guards false (G.realPath t) j =
      if E.mind.reads.outputs j then G.reads.scores false (G.realPath t) j -
        E.mind.reads.actionBar else -1 := rfl
  obtain ⟨t, ht, he⟩ := native_first_certificate ((G.native H false).search k) w
    (L := r) (U := r) hr.le hrH (fun s hs hlt j ↦ by rw [hr] at hs; linarith)
    (by rw [guard, ite_eq_left hw]; exact sub_nonneg.mpr hqual)
    (by
      intro s hs j hj hq
      have hsr : s = r := le_antisymm hs.2 hs.1
      subst s
      rw [guard] at hq
      have ho : E.mind.reads.outputs j = true := by
        split_ifs at hq with ho
        · exact ho
        · norm_num at hq
      exact ⟨by rw [guard, ite_eq_left hw]; exact sub_nonneg.mpr hqual, hmax j hj ho⟩)
  have htr : t = r := le_antisymm ht.2 ht.1
  subst t
  rw [E.support_record_eq, he]
  rfl

theorem next_release_of_record (ω : Ω) (H : ℝ≥0) (k : ℕ) (t : ℝ) (w : Fin N)
    (he : E.supportRecord H false k ω = (t, Sum.inl w)) :
    ((E.supportHistory ω).native H false).release (k + 1) = t + E.mind.pause false := by
  exact ((E.supportHistory ω).native H false).next_release k t w
    ((E.support_record_event_iff H false k ω t w).mp he)

theorem record_label_measurable (H : ℝ≥0) (k : ℕ) (w : Fin N) :
    MeasurableSet {ω | (E.supportRecord H false k ω).2 = Sum.inl w} :=
  (E.support_record_measurable H false k).snd (measurableSet_singleton _)

theorem rival_probability (H : ℝ≥0) (k : ℕ) (w j : Fin N) (hj : j ≠ w) (Q : ℝ)
    (hp : 1 - Q ≤ E.ground.μ.real {ω | (E.supportRecord H false k ω).2 = Sum.inl w}) :
    E.ground.μ.real {ω | (E.supportRecord H false k ω).2 = Sum.inl j} ≤ Q := by
  let := E.ground.probability
  have hsub : {ω | (E.supportRecord H false k ω).2 = Sum.inl j} ⊆
      {ω | (E.supportRecord H false k ω).2 = Sum.inl w}ᶜ := by
    intro ω ha hb
    exact hj (Sum.inl.inj (ha.symm.trans hb))
  have hc := probReal_add_probReal_compl (μ := E.ground.μ)
    (record_label_measurable E H k w)
  have hm := measureReal_mono (μ := E.ground.μ) hsub
  linarith

/-- A witnessed qualification before the reporting horizon gives the same retained
first slot; no earlier crossing by a rival is ignored. -/
theorem first_act_by_margins (ω : Ω) (H : ℝ≥0) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) H)
    (w : Fin N) (X : ℝ → Fin N → ℝ) (hw : E.mind.reads.outputs w = true)
    (he : ∀ t ∈ Icc (0 : ℝ) u, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i - X t i| <
        1 / 1000000)
    (hqual : E.mind.reads.actionBar + 1 / 1000000 < X u w)
    (hrivals : ∀ t ∈ Icc (0 : ℝ) u, ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      X t j < E.mind.reads.actionBar - 1 / 1000000) :
    ∃ t ∈ Icc (0 : ℝ) u, E.supportRecord H false 0 ω = (t, Sum.inl w) := by
  let G := E.supportHistory ω
  have guard (t : ℝ) (j : Fin N) : G.reads.guards false (G.realPath t) j =
      if E.mind.reads.outputs j then G.reads.scores false (G.realPath t) j -
        E.mind.reads.actionBar else -1 := rfl
  have hq : E.mind.reads.actionBar ≤ G.reads.scores false (G.realPath u) w := by
    have hl := (abs_lt.mp (he u ⟨hu.1, le_rfl⟩ w)).1
    linarith
  obtain ⟨t, ht, hevent⟩ := native_first_certificate ((G.native H false).search 0) w
    (L := 0) (U := u) (by rw [(G.native H false).initial_release]; exact hu.1) hu.2
    (fun s hs hlt j ↦ by rw [(G.native H false).initial_release] at hs; linarith)
    (by rw [guard, ite_eq_left hw]; exact sub_nonneg.mpr hq)
    (by
      intro s hs j hj hguard
      rw [guard] at hguard
      split_ifs at hguard with ho
      · have hl := hrivals s hs j hj ho
        have hh := (abs_lt.mp (he s hs j)).2
        exact False.elim (by linarith)
      · norm_num at hguard)
  exact ⟨t, ht, by rw [E.support_record_eq, hevent]; rfl⟩

/-- MT18.1's complete first-response comparison at E = 10⁻⁶. -/
theorem first_act_from_margins (ω : Ω) (H : ℝ≥0) (w : Fin N) (X : ℝ → Fin N → ℝ)
    (hw : E.mind.reads.outputs w = true)
    (he : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i - X t i| <
        1 / 1000000)
    (hqual : E.mind.reads.actionBar + 1 / 1000000 < X H w)
    (hrivals : ∀ t ∈ Icc (0 : ℝ) H, ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      X t j < E.mind.reads.actionBar - 1 / 1000000) :
    ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl w) := by
  apply first_act_excluding_rivals E ω H w hw
  · have hl := (abs_lt.mp (he H ⟨H.coe_nonneg, le_rfl⟩ w)).1
    linarith
  · intro t ht j hj ho
    have hu := (abs_lt.mp (he t ht j)).2
    linarith [hrivals t ht j hj ho]

end
end MindFormal.TaskPreparations
