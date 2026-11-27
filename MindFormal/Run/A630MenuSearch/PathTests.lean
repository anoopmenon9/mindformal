import MindFormal.Tools.A630MenuSearch.DeclaredMenu
import MindFormal.Run.A630TwoRaces.NativePaths
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set
variable {N M : ℕ} {g f : ℝ → Fin N → ℝ} {r H : ℝ}

def nativeChoice (S : NativeSearch g f r H) : Option (Fin N) := S.event.map Prod.snd

def pathCriterion (g f : ℝ → Fin N → ℝ) (r H : ℝ) (i : Fin N) : Prop :=
  ∃ t, r ≤ t ∧ t ≤ H ∧ 0 ≤ g t i ∧
    (∀ s, r ≤ s → s < t → ∀ j, g s j < 0) ∧
    (∀ j, 0 ≤ g t j → f t j ≤ f t i) ∧
    (∀ j, 0 ≤ g t j → f t j = f t i → i ≤ j)

theorem nativeChoice_some_iff (S : NativeSearch g f r H) (i : Fin N) :
    nativeChoice S = some i ↔ ∃ t, S.event = some (t, i) := by
  cases he : S.event with
  | none => simp [nativeChoice, he]
  | some p =>
    rcases p with ⟨t, j⟩
    simp [nativeChoice, he, eq_comm]

theorem choice_path_iff (S : NativeSearch g f r H) (i : Fin N) :
    nativeChoice S = some i ↔ pathCriterion g f r H i := by
  simp only [nativeChoice_some_iff, native_event_iff, pathCriterion]

theorem choice_none_iff (S : NativeSearch g f r H) :
    nativeChoice S = none ↔ ∀ t ∈ Icc r H, ∀ i, g t i < 0 := by
  have he : nativeChoice S = none ↔ S.event = none := by
    cases h : S.event <;> simp [nativeChoice, h]
  rw [he, native_none_iff]

/-- Exact agreement with the independently constructed inspection
benchmark. All native rivals, release scores, ties and the no-acceptance
branch are retained. The embedding lets the menu be a proper subset of
the full normalization pool. -/
theorem satisficer_path_iff (D : DeclaredMenu M) (embed : Fin M ↪ Fin N)
    (S : NativeSearch g f r H) :
    nativeChoice S = D.first.map embed ↔
      match D.first with
      | none => ∀ t ∈ Icc r H, ∀ i, g t i < 0
      | some i => pathCriterion g f r H (embed i) := by
  cases he : D.first with
  | none => simpa only [he, Option.map_none] using choice_none_iff S
  | some i => simpa only [he, Option.map_some] using choice_path_iff S (embed i)

/-- Only the no-earlier-in-inspection prefix is excluded. There is no
condition after the first choice, nor an assumption that sequential focus
inhibits another output. This formulation includes every off-menu rival. -/
structure InspectionProtocol (g : ℝ → Fin N → ℝ) (H : ℝ) (label : Fin M ↪ Fin N) where
  start : Fin M → ℝ
  finish : Fin M → ℝ
  nonnegative : ∀ m, 0 ≤ start m
  duration : ∀ m, start m ≤ finish m
  horizon : ∀ m, finish m ≤ H
  ordered : ∀ k m, k < m → finish k < start m
  outside : ∀ t ∈ Icc 0 H,
    (∀ s, 0 ≤ s → s < t → ∀ k, s ∈ Icc (start k) (finish k) → g s (label k) < 0) →
    ∀ j, 0 ≤ g t j → ∃ k, j = label k ∧ t ∈ Icc (start k) (finish k)

theorem sequential_path_iff {label : Fin M ↪ Fin N}
    (P : InspectionProtocol g H label) (S : NativeSearch g f 0 H) (m : Fin M) :
    nativeChoice S = some (label m) ↔
      (∀ k < m, ∀ t ∈ Icc (P.start k) (P.finish k), g t (label k) < 0) ∧
      ∃ t ∈ Icc (P.start m) (P.finish m), 0 ≤ g t (label m) := by
  constructor
  · intro h
    obtain ⟨t, hit⟩ := (nativeChoice_some_iff S _).mp h
    have ha := S.attained t (label m) hit
    obtain ⟨k, hk, hkt⟩ := P.outside t ⟨ha.1, ha.2.1⟩
      (fun s hs hst k _ ↦ S.earliest t (label m) hit s hs hst (label k)) _ ha.2.2
    have hkm : k = m := label.injective hk.symm
    subst k
    refine ⟨?_, t, hkt, ha.2.2⟩
    intro k hkm s hs
    exact S.earliest t (label m) hit s ((P.nonnegative k).trans hs.1)
      (hs.2.trans_lt ((P.ordered k m hkm).trans_le hkt.1)) (label k)
  · rintro ⟨fail, t, ht, hq⟩
    obtain ⟨s, j, hit, hst⟩ := native_qualified_by S
      ⟨(P.nonnegative m).trans ht.1, ht.2.trans (P.horizon m)⟩ (label m) hq
    have ha := S.attained s j hit
    obtain ⟨k, rfl, hks⟩ := P.outside s ⟨ha.1, ha.2.1⟩
      (fun z hz hzs k _ ↦ S.earliest s j hit z hz hzs (label k)) j ha.2.2
    have hkm : k = m := by
      rcases lt_trichotomy k m with h | h | h
      · exact False.elim ((not_lt_of_ge ha.2.2) (fail k h s hks))
      · exact h
      · exact False.elim ((ht.2.trans_lt ((P.ordered m k h).trans_le hks.1)).not_ge hst)
    subst k
    exact (nativeChoice_some_iff S _).mpr ⟨s, hit⟩

end
end MindFormal.A630MenuSearch
