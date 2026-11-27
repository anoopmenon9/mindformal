import MindFormal.Run.A630MenuSearch.Optimizer
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set
variable {N M : ℕ} {g f : ℝ → Fin N → ℝ} {H : ℝ}

theorem sequential_none_iff {label : Fin M ↪ Fin N}
    (P : InspectionProtocol g H label) (S : NativeSearch g f 0 H) :
    nativeChoice S = none ↔ ∀ m, ∀ t ∈ Icc (P.start m) (P.finish m), g t (label m) < 0 := by
  rw [choice_none_iff]
  constructor
  · intro h m t ht
    exact h t ⟨(P.nonnegative m).trans ht.1, ht.2.trans (P.horizon m)⟩ (label m)
  · intro h t ht i
    apply lt_of_not_ge
    intro hq
    obtain ⟨m, rfl, hm⟩ := P.outside t ht (fun _ _ _ k hk ↦ h k _ hk) i hq
    exact (h m t hm).not_ge hq

theorem inspection_endpoint_iff {ν T z need length : ℝ} (hν : 0 < ν)
    (hL : 0 ≤ length) (hs : z < need) :
    (∃ t ∈ Icc 0 length, need ≤ referenceActivity ν T z t) ↔
      need ≤ referenceActivity ν T z length := by
  constructor
  · rintro ⟨t, ht, hq⟩
    by_cases hr : need < T
    · exact hq.trans ((referenceActivity_strictMono hν (hs.trans hr)).monotone ht.2)
    · exact False.elim ((unreachable_reference hν hs (le_of_not_gt hr) ht.1).not_ge hq)
  · intro h
    exact ⟨length, ⟨hL, le_rfl⟩, h⟩

/-- Empty qualifying sets remain empty. Finite requirements use the
inherited start and actual inspection length, with endpoint equality
accepted and limiting target equality excluded by `inspection_endpoint_iff`. -/
theorem inspection_slot_iff {label : Fin M ↪ Fin N}
    (P : InspectionProtocol g H label) (ν : ℝ) (T z : Fin M → ℝ)
    (need : Fin M → Option ℝ) (hν : 0 < ν)
    (starts : ∀ m h, need m = some h → z m < h)
    (held : ∀ m t, t ∈ Icc (P.start m) (P.finish m) →
      (0 ≤ g t (label m) ↔ ∃ h, need m = some h ∧
        h ≤ referenceActivity ν (T m) (z m) (t - P.start m))) (m : Fin M) :
    (∃ t ∈ Icc (P.start m) (P.finish m), 0 ≤ g t (label m)) ↔
      ∃ h, need m = some h ∧
        h ≤ referenceActivity ν (T m) (z m) (P.finish m - P.start m) := by
  constructor
  · rintro ⟨t, ht, hq⟩
    obtain ⟨h, hn, hh⟩ := (held m t ht).mp hq
    refine ⟨h, hn, (inspection_endpoint_iff hν
      (sub_nonneg.mpr (P.duration m)) (starts m h hn)).mp ?_⟩
    exact ⟨t - P.start m, ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩, hh⟩
  · rintro ⟨h, hn, hh⟩
    exact ⟨P.finish m, ⟨P.duration m, le_rfl⟩,
      (held m _ ⟨P.duration m, le_rfl⟩).mpr ⟨h, hn, hh⟩⟩

/-- The exact printed terminal-activity version of the sequential test.
The first acceptable position is specified by the declared benchmark;
the no-outside-action condition is only on its no-choice prefix. -/
theorem sequential_declared_iff (D : DeclaredMenu M) (embed : Fin M ↪ Fin N)
    (P : InspectionProtocol g H (D.order.toEmbedding.trans embed))
    (S : NativeSearch g f 0 H) (m : Fin M)
    (accepts : D.aspiration m ≤ D.value (D.order m))
    (earlier : ∀ k < m, D.value (D.order k) < D.aspiration k)
    (ν : ℝ) (T z : Fin M → ℝ) (need : Fin M → Option ℝ) (hν : 0 < ν)
    (starts : ∀ k h, need k = some h → z k < h)
    (held : ∀ k t, t ∈ Icc (P.start k) (P.finish k) →
      (0 ≤ g t (embed (D.order k)) ↔ ∃ h, need k = some h ∧
        h ≤ referenceActivity ν (T k) (z k) (t - P.start k))) :
    nativeChoice S = D.first.map embed ↔
      (∀ k < m, ∀ h, need k = some h →
        referenceActivity ν (T k) (z k) (P.finish k - P.start k) < h) ∧
      (∃ h, need m = some h ∧
        h ≤ referenceActivity ν (T m) (z m) (P.finish m - P.start m)) := by
  rw [(D.first_eq_some_iff m).mpr ⟨accepts, earlier⟩, Option.map_some]
  change nativeChoice S = some ((D.order.toEmbedding.trans embed) m) ↔ _
  rw [sequential_path_iff P S m]
  have slot := inspection_slot_iff P ν T z need hν starts held
  constructor
  · rintro ⟨fail, pass⟩
    refine ⟨?_, (slot m).mp pass⟩
    intro k hkm h hn
    apply lt_of_not_ge
    intro hq
    obtain ⟨t, ht, hh⟩ := (slot k).mpr ⟨h, hn, hq⟩
    exact (fail k hkm t ht).not_ge hh
  · rintro ⟨fail, pass⟩
    refine ⟨?_, (slot m).mpr pass⟩
    intro k hkm t ht
    apply lt_of_not_ge
    intro hq
    obtain ⟨h, hn, hh⟩ := (slot k).mp ⟨t, ht, hq⟩
    exact (fail k hkm h hn).not_ge hh

end
end MindFormal.A630MenuSearch
