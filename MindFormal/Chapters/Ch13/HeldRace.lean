import MindFormal.Chapters.Ch13.Requirement
set_option linter.style.header false

namespace MindFormal.Choice
noncomputable section
open Set

/-- RT1.5: a held positive-requirement race from rest is represented in both
directions by the deadline and cross-product inequalities, with fixed priority.
Targets may be zero or unreachable. These are tests of a computed comparison,
not a claim that the noisy state is frozen. -/
theorem held_first_iff {N : ℕ} (target need : Fin N → ℝ) {ν H : ℝ}
    (hν : 0 < ν) (hH : 0 ≤ H) (hn : ∀ j, 0 < need j) (i : Fin N) :
    (∃ t ≤ H, FirstAt (fun j ↦ referenceActivity ν (target j) 0) need t i) ↔
      need i ≤ referenceActivity ν (target i) 0 H ∧
      ∀ j, 0 < target j →
        need i * target j ≤ need j * target i ∧
        (need i * target j = need j * target i → i ≤ j) := by
  constructor
  · rintro ⟨t,ht,hf⟩
    have hh := firstAt_reference_time hν target (fun _ ↦ 0) need hf (hn i)
    have hi : 0 < target i := (hn i).trans hh.1
    have hw := (firstAt_exists_iff_reachableWinner target (fun _ ↦ 0) need hν hn i).mp ⟨t,hf⟩
    refine ⟨(qualification_iff hν (hn i) hh.1).mpr (hh.2 ▸ ht), fun j hj ↦ ?_⟩
    by_cases hr : need j < target j
    · have hfrac := hw.2.1 j hr
      simp only [climbFraction,sub_zero] at hfrac
      refine ⟨(div_le_div_iff₀ hi hj).mp hfrac, fun he ↦ ?_⟩
      apply hw.2.2 j hr
      simp only [climbFraction,sub_zero]
      exact (div_eq_div_iff hi.ne' hj.ne').mpr he
    · have hjn : target j ≤ need j := le_of_not_gt hr
      have hs : need i * target j < need j * target i := by
        nlinarith [mul_pos (hn j) (sub_pos.mpr hh.1),
          mul_nonneg (hn i).le (sub_nonneg.mpr hjn)]
      exact ⟨hs.le,fun he ↦ False.elim (hs.ne he)⟩
  · rintro ⟨hd,hpair⟩
    have hr : need i < target i := by
      by_contra hh
      exact (not_lt_of_ge hd) (unreachable_reference hν (hn i) (le_of_not_gt hh) hH)
    have hi : 0 < target i := (hn i).trans hr
    have hw : ReachableWinner target (fun _ ↦ 0) need i := by
      refine ⟨hr,fun j hj ↦ ?_,fun j hj he ↦ ?_⟩
      · simp only [climbFraction,sub_zero]
        exact (div_le_div_iff₀ hi ((hn j).trans hj)).mpr (hpair j ((hn j).trans hj)).1
      · apply (hpair j ((hn j).trans hj)).2
        simp only [climbFraction,sub_zero] at he
        exact (div_eq_div_iff hi.ne' ((hn j).trans hj).ne').mp he
    obtain ⟨t,hf⟩ := (firstAt_exists_iff_reachableWinner target (fun _ ↦ 0) need hν hn i).mpr hw
    refine ⟨t,?_,hf⟩
    rw [(firstAt_reference_time hν target (fun _ ↦ 0) need hf (hn i)).2]
    exact (qualification_iff hν (hn i) hr).mp hd

/-- The exact strict deadline test for deferral. Equality at the deadline
counts as a hit; the nonnegative targets are the normalized complete pool. -/
theorem held_deferral_iff {N : ℕ} (target need : Fin N → ℝ) {ν H : ℝ}
    (hν : 0 < ν) (hH : 0 ≤ H) (hT : ∀ j, 0 ≤ target j) :
    (∀ t ∈ Icc (0 : ℝ) H, ∀ j, referenceActivity ν (target j) 0 t < need j) ↔
      ∀ j, referenceActivity ν (target j) 0 H < need j := by
  refine ⟨fun h j ↦ h H ⟨hH,le_rfl⟩ j, fun h t ht j ↦ ?_⟩
  by_cases hp : 0 < target j
  · exact ((referenceActivity_strictMono hν hp).monotone ht.2).trans_lt (h j)
  · have hz : target j = 0 := le_antisymm (le_of_not_gt hp) (hT j)
    simpa [hz,referenceActivity] using h j

/-- One common pair is tested across the entire finite menu family. Taking
an existential pair outside this equivalence prevents fitting each row anew. -/
theorem held_table_iff {N M : ℕ} (target : Fin M → Fin N → ℝ)
    (need : Fin N → ℝ) (deadline : Fin M → ℝ) (winner : Fin M → Fin N) {ν : ℝ}
    (hν : 0 < ν) (hH : ∀ m, 0 ≤ deadline m) (hn : ∀ j, 0 < need j) :
    (∀ m, ∃ t ≤ deadline m,
      FirstAt (fun j ↦ referenceActivity ν (target m j) 0) need t (winner m)) ↔
      ∀ m, need (winner m) ≤ referenceActivity ν (target m (winner m)) 0 (deadline m) ∧
        ∀ j, 0 < target m j →
          need (winner m) * target m j ≤ need j * target m (winner m) ∧
          (need (winner m) * target m j = need j * target m (winner m) → winner m ≤ j) := by
  exact forall_congr' fun m ↦ held_first_iff (target m) need hν (hH m) hn (winner m)

/-- The common support vector is put through each menu's complete pool.
Unlisted candidates have zero comparison target and positive requirements,
so cannot win. The background remains in every pool. -/
def menu_target {N M : ℕ} (σ g : ℝ) (menu : Fin M → Finset (Fin N))
    (background : Fin M → ℝ) (z : Fin N → ℝ) (m : Fin M) (i : Fin N) : ℝ :=
  if i ∈ menu m then max (z i / (σ + background m + ∑ j ∈ menu m, z j) - g) 0 else 0

/-- RT1.5's finite feasibility equivalence includes deferral rows and one
common support/requirement pair outside ALL menus. Every target is computed
from that pair and the declared background, not fitted separately to a row. -/
theorem common_held_profile_iff {N M : ℕ} (σ g ν : ℝ) (menu : Fin M → Finset (Fin N))
    (background deadline : Fin M → ℝ) (choice : Fin M → Option (Fin N))
    (hν : 0 < ν) (hH : ∀ m, 0 ≤ deadline m) :
    (∃ z need : Fin N → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, 0 < need i) ∧
      (∀ m, choice m = none → ∀ t ∈ Icc (0 : ℝ) (deadline m), ∀ j,
        referenceActivity ν (menu_target σ g menu background z m j) 0 t < need j) ∧
      (∀ m i, choice m = some i → ∃ t ≤ deadline m,
        FirstAt (fun j ↦ referenceActivity ν (menu_target σ g menu background z m j) 0) need t i)) ↔
    (∃ z need : Fin N → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, 0 < need i) ∧
      (∀ m, choice m = none → ∀ j,
        referenceActivity ν (menu_target σ g menu background z m j) 0 (deadline m) < need j) ∧
      (∀ m i, choice m = some i →
        need i ≤ referenceActivity ν (menu_target σ g menu background z m i) 0 (deadline m) ∧
        ∀ j, 0 < menu_target σ g menu background z m j →
          need i * menu_target σ g menu background z m j ≤
            need j * menu_target σ g menu background z m i ∧
          (need i * menu_target σ g menu background z m j =
            need j * menu_target σ g menu background z m i → i ≤ j))) := by
  apply exists_congr
  intro z
  apply exists_congr
  intro need
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hn
  apply and_congr
  · apply forall_congr'
    intro m
    apply imp_congr_right
    intro _
    exact held_deferral_iff _ _ hν (hH m) (fun j ↦ by
      unfold menu_target
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl)
  · apply forall_congr'
    intro m
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro _
    exact held_first_iff _ _ hν (hH m) hn i

end
end MindFormal.Choice
