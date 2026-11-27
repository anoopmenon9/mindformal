import MindFormal.Tools.A699Shared.PassageTime
import MindFormal.Tools.A699Shared.IndependentRace
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Scalar comparison through the first arrival among all coordinates.
This intermediate path predicate is derived from target bounds below;
it does not require bounds during the later continuing experiment. -/
def RacePrefixComparison {I : Type*} (H : ℝ≥0) (α : ℝ)
    (x lo hi : I → C(HorizonTime (H : ℝ), ℝ)) : Prop :=
  ∀ t, (∀ j, ∀ s < t, x j s < α) → ∀ j, lo j t ≤ x j t ∧ x j t ≤ hi j t

/-- A slow comparison hit forces some actual hit no later. This uses
comparison only before the first actual arrival, including the endpoints. -/
theorem prefix_first_le_slow {I : Type*} (H : ℝ≥0) (α : ℝ)
    (x lo hi : I → C(HorizonTime (H : ℝ), ℝ))
    (hc : RacePrefixComparison H α x lo hi) (k : I)
    (hk : ∀ j, compactFirstHit H.coe_nonneg α (x k) ≤
      compactFirstHit H.coe_nonneg α (x j)) (i : I)
    (hiH : compactFirstHit H.coe_nonneg α (lo i) ≤ H) :
    compactFirstHit H.coe_nonneg α (x k) ≤ compactFirstHit H.coe_nonneg α (lo i) := by
  by_contra hh
  have hlt := lt_of_not_ge hh
  obtain ⟨t, ht, hh, _⟩ := compactFirstHit_attained H α (lo i) hiH
  have hb : ∀ j, ∀ s < t, x j s < α := by
    intro j s hst
    apply compactFirstHit_before H.coe_nonneg α (x j) s
    exact (horizonClock_strictMono hst).trans_le
      (by simpa only [horizonClock, ← ht] using hlt.le.trans (hk j))
  have hxi := compactFirstHit_le_of_hit H.coe_nonneg α (x i) t
    (hh.trans (hc t hb i).1)
  exact (not_le_of_gt hlt) ((hk i).trans (by simpa only [← ht] using hxi))

/-- At the first actual hit, every slow comparison time is at least that
time; a slow comparison tied there forces an actual tie; every actual
coordinate tied there has already hit in its fast comparison. -/
theorem prefix_at_first {I : Type*} (H : ℝ≥0) (α : ℝ)
    (x lo hi : I → C(HorizonTime (H : ℝ), ℝ))
    (hc : RacePrefixComparison H α x lo hi) (k : I)
    (hk : ∀ j, compactFirstHit H.coe_nonneg α (x k) ≤
      compactFirstHit H.coe_nonneg α (x j))
    (hkH : compactFirstHit H.coe_nonneg α (x k) ≤ H) :
    ∀ j,
      compactFirstHit H.coe_nonneg α (x k) ≤ compactFirstHit H.coe_nonneg α (lo j) ∧
      (compactFirstHit H.coe_nonneg α (lo j) = compactFirstHit H.coe_nonneg α (x k) →
        compactFirstHit H.coe_nonneg α (x j) = compactFirstHit H.coe_nonneg α (x k)) ∧
      (compactFirstHit H.coe_nonneg α (x j) = compactFirstHit H.coe_nonneg α (x k) →
        compactFirstHit H.coe_nonneg α (hi j) ≤ compactFirstHit H.coe_nonneg α (x k)) := by
  obtain ⟨t, ht, _, _⟩ := compactFirstHit_attained H α (x k) hkH
  have hb : ∀ j, ∀ s < t, x j s < α := by
    intro j s hst
    apply compactFirstHit_before H.coe_nonneg α (x j) s
    exact (horizonClock_strictMono hst).trans_le
      (by simpa only [horizonClock, ← ht] using hk j)
  intro j
  refine ⟨?_, ?_, ?_⟩
  · by_contra hh
    have hlt := lt_of_not_ge hh
    have he := prefix_first_le_slow H α x lo hi hc k hk j (hlt.le.trans hkH)
    exact (not_le_of_gt hlt) he
  · intro he
    apply le_antisymm _ (hk j)
    have hh := compactFirstHit_hit_at H α (lo j) t (he.trans ht)
    have hxi := compactFirstHit_le_of_hit H.coe_nonneg α (x j) t
      (hh.trans (hc t hb j).1)
    simpa only [ht] using hxi
  · intro he
    have hh := compactFirstHit_hit_at H α (x j) t (he.trans ht)
    have hhi := compactFirstHit_le_of_hit H.coe_nonneg α (hi j) t
      (hh.trans (hc t hb j).2)
    simpa only [ht] using hhi

/-- The pathwise lower and upper first-label event inclusions. Strict
rivals win a tie against the designated candidate; weak rivals lose that
tie. Taking every rival weak gives the non-exclusive read. The proof needs
target comparison only up to the first actual arrival, retains the zero
atom and closed deadline, and makes no independence assumption. -/
theorem prefix_race_sandwich {n : ℕ} (H : ℝ≥0) (α : ℝ)
    (x lo hi : Fin (n + 1) → C(HorizonTime (H : ℝ), ℝ))
    (hc : RacePrefixComparison H α x lo hi) (i : Fin (n + 1)) (strict : Fin n → Bool) :
    let tx := fun j ↦ compactFirstHit H.coe_nonneg α (x j)
    let tl := fun j ↦ compactFirstHit H.coe_nonneg α (lo j)
    let th := fun j ↦ compactFirstHit H.coe_nonneg α (hi j)
    ((tl i ≤ H ∧ ∀ j, th (i.succAbove j) ∈ survivalSet (strict j) (tl i)) →
      tx i ≤ H ∧ ∀ j, tx (i.succAbove j) ∈ survivalSet (strict j) (tx i)) ∧
    ((tx i ≤ H ∧ ∀ j, tx (i.succAbove j) ∈ survivalSet (strict j) (tx i)) →
      th i ≤ H ∧ ∀ j, tl (i.succAbove j) ∈ survivalSet (strict j) (th i)) := by
  dsimp only
  let tx := fun j ↦ compactFirstHit H.coe_nonneg α (x j)
  let tl := fun j ↦ compactFirstHit H.coe_nonneg α (lo j)
  let th := fun j ↦ compactFirstHit H.coe_nonneg α (hi j)
  obtain ⟨k, _, hk⟩ := Set.exists_min_image univ tx (Set.toFinite _)
    (Set.univ_nonempty : (univ : Set (Fin (n + 1))).Nonempty)
  have hmin (j) : tx k ≤ tx j := hk j (mem_univ _)
  have hsurv (b : Bool) (u v : ℝ≥0∞) (h : v ∈ survivalSet b u) : u ≤ v := by
    cases b
    · exact h
    · exact le_of_lt h
  constructor
  · rintro ⟨hH, hr⟩
    have hklo : tx k ≤ tl i := prefix_first_le_slow H α x lo hi hc k hmin i hH
    have hp := prefix_at_first H α x lo hi hc k hmin (hklo.trans hH)
    have hik : tx i = tx k := by
      by_cases hki : k = i
      · rw [hki]
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hki
      have hlohi : tl i ≤ th k := by simpa only [hj] using hsurv _ _ _ (hr j)
      have he : tl i = tx k := le_antisymm
        (hlohi.trans ((hp k).2.2 rfl)) hklo
      exact (hp i).2.1 he
    refine ⟨by change tx i ≤ H; rw [hik]; exact hklo.trans hH, ?_⟩
    intro j
    cases hs : strict j
    · change tx i ≤ tx (i.succAbove j)
      rw [hik]
      exact hmin _
    · change tx i < tx (i.succAbove j)
      apply lt_of_le_of_ne (hik ▸ hmin _) ?_
      intro he
      have hfast := (hp (i.succAbove j)).2.2 (he.symm.trans hik)
      have hstrict : tl i < th (i.succAbove j) := by
        simpa only [hs, survivalSet, ↓reduceIte, mem_Ioi, tl, th] using hr j
      exact (not_lt_of_ge (hfast.trans hklo)) hstrict
  · rintro ⟨hH, hr⟩
    have hik : tx i = tx k := by
      apply le_antisymm _ (hmin i)
      by_cases hki : k = i
      · rw [hki]
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hki
      simpa only [hj] using hsurv _ _ _ (hr j)
    have hp := prefix_at_first H α x lo hi hc k hmin ((hmin i).trans hH)
    have hfast : th i ≤ tx i := by simpa only [hik] using (hp i).2.2 hik
    refine ⟨hfast.trans hH, ?_⟩
    intro j
    have hslow : tx i ≤ tl (i.succAbove j) := by simpa only [hik] using (hp _).1
    cases hs : strict j
    · change th i ≤ tl (i.succAbove j)
      exact hfast.trans hslow
    · change th i < tl (i.succAbove j)
      apply lt_of_le_of_ne (hfast.trans hslow) ?_
      intro he
      have hsame : tl (i.succAbove j) = tx k := by
        rw [← hik]
        exact le_antisymm (he ▸ hfast) hslow
      have hactual := (hp (i.succAbove j)).2.1 hsame
      change tx (i.succAbove j) = tx k at hactual
      have hstrict : tx i < tx (i.succAbove j) := by
        simpa only [hs, survivalSet, ↓reduceIte, mem_Ioi, tx] using hr j
      rw [hactual, ← hik] at hstrict
      exact (lt_irrefl _) hstrict

end
end MindFormal.A699Shared
