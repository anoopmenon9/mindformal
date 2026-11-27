import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Equations.NativeComparison
import MindFormal.Equations.FirstCrossing
set_option linter.style.header false

/-! Attained first-hit tests. The empty maximum is minus infinity; neither
clock is assigned priority over the other clock. -/
namespace MindFormal.A630TwoRaces
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

def guardImage {N : ℕ} (g : ℝ → Fin N → ℝ) (t : ℝ) : Set ℝ :=
  ⋃ i, (fun s ↦ g s i) '' Icc 0 t

def guardMaximum {N : ℕ} (g : ℝ → Fin N → ℝ) (t : ℝ) : WithBot ℝ :=
  if (guardImage g t).Nonempty then ↑(sSup (guardImage g t)) else ⊥

theorem guardMaximum_negative {N : ℕ} (g : ℝ → Fin N → ℝ) (t : ℝ)
    (hc : ∀ i, ContinuousOn (fun s ↦ g s i) (Icc 0 t)) :
    guardMaximum g t < ((0 : ℝ) : WithBot ℝ) ↔ ∀ s ∈ Icc 0 t, ∀ i, g s i < 0 := by
  classical
  have hcomp : IsCompact (guardImage g t) :=
    isCompact_iUnion fun i ↦ isCompact_Icc.image_of_continuousOn (hc i)
  by_cases hn : (guardImage g t).Nonempty
  · obtain ⟨m, hm⟩ := hcomp.exists_isGreatest hn
    have he : sSup (guardImage g t) = m := hm.isLUB.csSup_eq hn
    rw [guardMaximum, ite_eq_left hn, he]
    rw [WithBot.coe_lt_coe]
    constructor
    · intro h s hs i
      exact lt_of_le_of_lt (hm.2 (mem_iUnion.mpr ⟨i, mem_image_of_mem _ hs⟩)) h
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp hm.1
      obtain ⟨s, hs, rfl⟩ := hi
      exact h s hs i
  · rw [guardMaximum, ite_eq_right hn]
    constructor
    · intro _ s hs i
      exact False.elim (hn ⟨g s i, mem_iUnion.mpr ⟨i, mem_image_of_mem _ hs⟩⟩)
    · intro _; exact WithBot.bot_lt_coe 0

def firstTime {N : ℕ} {g f : ℝ → Fin N → ℝ} {r H : ℝ}
    (S : NativeSearch g f r H) : WithTop ℝ :=
  match S.event with | none => ⊤ | some p => ↑p.1

theorem firstTime_after_iff {N : ℕ} {g f : ℝ → Fin N → ℝ} {H t : ℝ}
    (S : NativeSearch g f 0 H) (ht : t ∈ Icc 0 H) :
    (t : WithTop ℝ) < firstTime S ↔ ∀ s ∈ Icc 0 t, ∀ i, g s i < 0 := by
  cases he : S.event with
  | none =>
    simp only [firstTime, he, WithTop.coe_lt_top, true_iff]
    intro s hs i
    exact S.deferred he s ⟨hs.1, hs.2.trans ht.2⟩ i
  | some p =>
    simp only [firstTime, he, WithTop.coe_lt_coe]
    constructor
    · intro h s hs i
      exact S.earliest p.1 p.2 he s hs.1 (hs.2.trans_lt h) i
    · intro h
      by_contra hn
      have hp := S.attained p.1 p.2 he
      exact (not_lt_of_ge hp.2.2) (h p.1 ⟨hp.1, le_of_not_gt hn⟩ p.2)

theorem first_race_test {N : ℕ} {gO fO gY fY : ℝ → Fin N → ℝ} {H t : ℝ}
    (O : NativeSearch gO fO 0 H) (Y : NativeSearch gY fY 0 H) (i : Fin N)
    (hit : O.event = some (t, i)) :
    firstTime O < firstTime Y ↔ guardMaximum gY t < ((0 : ℝ) : WithBot ℝ) := by
  have ht := O.attained t i hit
  have he : firstTime O = (t : WithTop ℝ) := by simp [firstTime, hit]
  rw [he, firstTime_after_iff Y ⟨ht.1, ht.2.1⟩]
  exact (guardMaximum_negative gY t fun j ↦ (Y.continuous_guard j).mono
    (Icc_subset_Icc le_rfl ht.2.1)).symm

theorem simultaneous_qualifications {N : ℕ} {gO fO gY fY : ℝ → Fin N → ℝ}
    {H t : ℝ} (O : NativeSearch gO fO 0 H) (Y : NativeSearch gY fY 0 H)
    (i j : Fin N) (hO : O.event = some (t, i)) (hY : Y.event = some (t, j)) :
    firstTime O = firstTime Y ∧ 0 ≤ gO t i ∧ 0 ≤ gY t j ∧
      (∀ k, 0 ≤ gO t k → fO t k ≤ fO t i) ∧
      (∀ k, 0 ≤ gY t k → fY t k ≤ fY t j) ∧
      (∀ k, 0 ≤ gO t k → fO t k = fO t i → i ≤ k) ∧
      (∀ k, 0 ≤ gY t k → fY t k = fY t j → j ≤ k) := by
  exact ⟨by simp [firstTime, hO, hY], (O.attained t i hO).2.2,
    (Y.attained t j hY).2.2, O.maximal t i hO, Y.maximal t j hY,
    O.priority t i hO, Y.priority t j hY⟩

def heldFirstTime {N : ℕ} (ν : ℝ) (T z : Fin N → ℝ)
    (need : Fin N → Option ℝ) (menu : Finset (Fin N)) : WithTop ℝ :=
  menu.inf fun i ↦ optionalPassageTime ν (T i) (z i) (need i)

theorem heldFirstTime_iff {N : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (T z : Fin N → ℝ) (need : Fin N → Option ℝ) (menu : Finset (Fin N)) :
    heldFirstTime ν T z need menu ≤ (t : WithTop ℝ) ↔
      ∃ i ∈ menu, ∃ s ∈ Icc 0 t, ∃ h, need i = some h ∧
        h ≤ referenceActivity ν (T i) (z i) s := by
  classical
  rw [heldFirstTime, Finset.inf_le_iff (WithTop.coe_lt_top t)]
  constructor
  · rintro ⟨i, hi, hh⟩
    obtain ⟨h, hn, s, hs0, hst, hq⟩ := (optionalPassageTime_iff (need i) hν ht).mp hh
    exact ⟨i, hi, s, ⟨hs0, hst⟩, h, hn, hq⟩
  · rintro ⟨i, hi, s, hs, h, hn, hq⟩
    exact ⟨i, hi, (optionalPassageTime_iff (need i) hν ht).mpr
      ⟨h, hn, s, hs.1, hs.2, hq⟩⟩

theorem empty_search {g f : ℝ → Fin 0 → ℝ} {r H : ℝ} (S : NativeSearch g f r H) :
    S.event = none := by
  apply (native_none_iff S).mpr
  intro t ht i
  exact Fin.elim0 i

end
end MindFormal.A630TwoRaces
