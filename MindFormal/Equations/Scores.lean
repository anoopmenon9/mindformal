import MindFormal.Equations.FirstCrossing
import MindFormal.Equations.Foundations
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- 03.19: the nonnegative activity requirement defined from a nonempty
qualification set. Use `score_threshold` before treating this total infimum
as a threshold; the empty set is handled separately. -/
def scoreRequirement (score : ℝ → ℝ) (ω : ℝ) : ℝ :=
  sInf {x | 0 ≤ x ∧ ω ≤ score x}

/-- 03.19: for a continuous score, nondecreasing on nonnegative activity,
and a nonempty qualification set, its infimum is attained and qualification
is exactly activity above that infimum. Continuity is stated for a real-line
extension of the fixed-value score; no passage probability is asserted. -/
theorem score_threshold {score : ℝ → ℝ} {ω : ℝ}
    (hc : Continuous score) (hm : MonotoneOn score (Set.Ici 0))
    (hne : Set.Nonempty {x | 0 ≤ x ∧ ω ≤ score x}) :
    0 ≤ scoreRequirement score ω ∧
    ∀ x, 0 ≤ x → (ω ≤ score x ↔ scoreRequirement score ω ≤ x) := by
  have hb : BddBelow {x | 0 ≤ x ∧ ω ≤ score x} := ⟨0, fun _ hx ↦ hx.1⟩
  have hclosed : IsClosed {x | 0 ≤ x ∧ ω ≤ score x} :=
    isClosed_Ici.inter (isClosed_le continuous_const hc)
  have hmem := hclosed.csInf_mem hne hb
  refine ⟨hmem.1, fun x hx ↦ ⟨fun h ↦ csInf_le hb ⟨hx, h⟩, ?_⟩⟩
  intro hh
  exact hmem.2.trans (hm hmem.1 hx hh)

/-- 03.19: an empty nonnegative qualification set means that no nonnegative
activity ever qualifies. It must be represented by absence, not by the real
infimum of the empty set. This also covers constant scores below threshold. -/
theorem score_empty {score : ℝ → ℝ} {ω : ℝ}
    (hne : ¬ Set.Nonempty {x | 0 ≤ x ∧ ω ≤ score x}) :
    ∀ x, 0 ≤ x → score x < ω := by
  intro x hx
  exact lt_of_not_ge (fun h ↦ hne ⟨x, hx, h⟩)

/-- 03.19.
For a positive rate and nonnegative deadline, assume explicitly that score qualification along
the reference at every nonnegative time is equivalent to reaching the supplied finite
requirement, or is impossible when that requirement is absent. Then the optional passage time
is within the deadline exactly when that score qualifies somewhere in [0,H]; supplying the
read equivalence is a separate step. -/
theorem score_optional_passage {ν target start H ω : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (score : ℝ → ℝ) (need : Option ℝ)
    (hread : ∀ t, 0 ≤ t → (ω ≤ score (referenceActivity ν target start t) ↔
      ∃ a, need = some a ∧ a ≤ referenceActivity ν target start t)) :
    optionalPassageTime ν target start need ≤ (H : WithTop ℝ) ↔
      ∃ t ∈ Set.Icc 0 H, ω ≤ score (referenceActivity ν target start t) := by
  rw [optionalPassageTime_iff need hν hH]
  constructor
  · rintro ⟨a, ha, t, ht0, htH, ht⟩
    exact ⟨t, ⟨ht0, htH⟩, (hread t ht0).2 ⟨a, ha, ht⟩⟩
  · rintro ⟨t, ht, hh⟩
    obtain ⟨a, ha, hh⟩ := (hread t ht.1).1 hh
    exact ⟨a, ha, t, ht.1, ht.2, hh⟩

/-- 03.10, 03.19: with continuous scores initially below threshold, every
candidate qualifying at a first hit has score exactly the threshold. Hence
the score-based priority is precisely the activity-threshold priority, provided
qualification is equivalent at each time. This proves the missing tie bridge. -/
theorem scoreFirstAt_iff_firstAt {N : ℕ} (score x : Fin N → ℝ → ℝ)
    (need : Fin N → ℝ) (ω t : ℝ) (i : Fin N)
    (hc : ∀ j, Continuous (score j)) (hstart : ∀ j, score j 0 < ω)
    (hread : ∀ j s, 0 ≤ s → (ω ≤ score j s ↔ need j ≤ x j s)) :
    ScoreFirstAt score ω t i ↔ FirstAt x need t i := by
  have contact : ∀ (ht : 0 ≤ t),
      (∀ s, 0 ≤ s → s < t → ∀ j, score j s < ω) →
      ∀ j, ω ≤ score j t → score j t = ω := by
    intro ht hb j hj
    have hz := firstContact_eq_zero (G := fun s ↦ score j s - ω) ht
      ((hc j).sub continuous_const).continuousOn
      (by linarith [hstart j]) (by linarith)
      (fun s hs hst ↦ by linarith [hb s hs hst j])
    linarith
  constructor
  · rintro ⟨ht, hi, hb, _, hp⟩
    refine ⟨ht, (hread i t ht).1 hi, ?_, ?_⟩
    · intro s hs hst j
      exact lt_of_not_ge (fun h ↦ (not_le_of_gt (hb s hs hst j)) ((hread j s hs).2 h))
    · intro j hj
      apply hp j
      rw [contact ht hb j ((hread j t ht).2 hj), contact ht hb i hi]
  · rintro ⟨ht, hi, hb, hp⟩
    have hb' : ∀ s, 0 ≤ s → s < t → ∀ j, score j s < ω := by
      intro s hs hst j
      exact lt_of_not_ge (fun h ↦ (not_le_of_gt (hb s hs hst j)) ((hread j s hs).1 h))
    have hi' := (hread i t ht).2 hi
    have hei := contact ht hb' i hi'
    refine ⟨ht, hi', hb', ?_, ?_⟩
    · intro j
      rw [hei]
      by_cases hj : ω ≤ score j t
      · exact (contact ht hb' j hj).le
      · exact (lt_of_not_ge hj).le
    · intro j hj
      apply hp j
      apply (hread j t ht).1
      rw [hj, hei]

/-- 03.10, 03.19: two score-based selections at one time have the same label,
including constant reads and shared-innovation exact ties. Existence is not
assumed or proved here; uniqueness follows from maximality and fixed priority. -/
theorem scoreFirstAt_unique_label {N : ℕ} {score : Fin N → ℝ → ℝ} {ω t : ℝ}
    {i j : Fin N} (hi : ScoreFirstAt score ω t i) (hj : ScoreFirstAt score ω t j) : i = j := by
  have he : score j t = score i t := le_antisymm (hi.2.2.2.1 j) (hj.2.2.2.1 i)
  exact le_antisymm (hi.2.2.2.2 j he) (hj.2.2.2.2 i he.symm)

/-- 03.12.
From rest, with a common positive rate and positive requirement, a reachable largest target
selected by fixed priority among equally largest targets wins at some finite reference time.
Rivals may be unreachable; 03.12's live noisy conclusion needs its separate certificate. -/
theorem largest_target_first {N : ℕ} (target : Fin N → ℝ) {ν need : ℝ}
    (hν : 0 < ν) (hn : 0 < need) (i : Fin N) (hi : need < target i)
    (hmax : ∀ j, target j ≤ target i) (hp : ∀ j, target j = target i → i ≤ j) :
    ∃ t, FirstAt (fun j ↦ referenceActivity ν (target j) 0) (fun _ ↦ need) t i := by
  apply (firstAt_exists_iff_reachableWinner target (fun _ ↦ 0) (fun _ ↦ need)
    hν (fun _ ↦ hn) i).2
  refine ⟨hi, ?_, ?_⟩
  · intro j hj
    exact ordered_fraction hn le_rfl hj (hmax j)
  · intro j hj he
    apply hp j
    dsimp [climbFraction] at he
    simp only [sub_zero] at he
    have htj : 0 < target j := hn.trans hj
    have hti : 0 < target i := hn.trans hi
    have he' := (div_eq_div_iff hti.ne' htj.ne').1 he
    nlinarith

/-- 03.7.
For two reference options starting at zero with a common positive rate and positive
requirements strictly below their respective targets, the first option's logarithmic arrival
time is no greater exactly when its need-to-target fraction is no greater. This is 03.7's
two-option reference ordering. -/
theorem reference_race_from_rest {ν a b h k : ℝ} (hν : 0 < ν)
    (hh : 0 < h) (ha : h < a) (hk : 0 < k) (hb : k < b) :
    passageTime ν a 0 h ≤ passageTime ν b 0 k ↔ h / a ≤ k / b := by
  simpa [climbFraction] using passageTime_le_iff_fraction hν hh ha hk hb

end
end MindFormal
