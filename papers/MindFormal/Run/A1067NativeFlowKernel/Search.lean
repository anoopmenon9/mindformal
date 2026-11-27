/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1067NativeFlowKernel.Functional
import MindFormal.Run.GroupsWorld.InheritedPieces
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **The native search is the first closed-guard hit and the priority selection** (02.12, P3-61
C.3). A native search on a continuous state path, from a release in `[0, ∞)`, with no carried
pulse, records its event at exactly the first hit of the largest guard at or after the release, and
the label it records is the priority selection at the hit; it defers exactly when there is no hit by
`H`. Two paths agreeing up to the first hit of one have the same first hit. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open Set Filter Topology
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [LocallyCompactSpace V] {N : ℕ}
  [NeZero N] {G S : V → Fin N → ℝ}
  {H : ℝ≥0}

theorem IccExtend_eq (z : C(HorizonTime (H : ℝ), V)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    Set.IccExtend H.2 z t = z ⟨t, ht⟩ :=
  Set.IccExtend_of_mem H.2 z ht

theorem evalAt_eq (z : C(HorizonTime (H : ℝ), V)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    evalAt H.2 z t = z ⟨t, ht⟩ := evalAt_of_mem H.2 z ht

theorem hitSet_gmax_iff (z : C(HorizonTime (H : ℝ), V)) (b t : ℝ) :
    t ∈ hitSet (gmax G) z b ↔ ∃ ht : t ∈ Icc (0 : ℝ) H, b ≤ t ∧ ∃ i, 0 ≤ G (z ⟨t, ht⟩) i := by
  simp only [hitSet, mem_ofPred_eq]
  exact exists_congr fun ht ↦ and_congr_right fun _ ↦ zero_le_gmax_iff G _

/-- **A recorded native event is the first hit, with the priority selection at it.** -/
theorem search_event_some (z : C(HorizonTime (H : ℝ), V)) {b : ℝ} {r : ℝ≥0} (hr : r = 0)
    (s : NativeSearch (residualGuard r fun t ↦ G (Set.IccExtend H.2 z t))
      (fun t ↦ S (Set.IccExtend H.2 z t)) b H)
    {a : ℝ} {i : Fin N} (he : s.event = some (a, i)) :
    hitTime (gmax G) H (z, b) = a ∧ PrioritySelected G S (evalAt H.2 z a) i := by
  subst hr
  obtain ⟨hba, haH, hga⟩ := s.attained a i he
  rw [residualGuard_qualifies] at hga
  have ha0 : 0 ≤ a := by simpa using hga.1
  have haI : a ∈ Icc (0 : ℝ) H := ⟨ha0, haH⟩
  have hmem : a ∈ hitSet (gmax G) z b := by
    rw [hitSet_gmax_iff]
    exact ⟨haI, hba, i, by rw [← IccExtend_eq z haI]; exact hga.2⟩
  have hne : (hitSet (gmax G) z b).Nonempty := ⟨a, hmem⟩
  refine ⟨?_, ?_⟩
  · simp only [hitTime, hne, ↓reduceIte]
    refine le_antisymm (csInf_le ⟨0, fun _ ht ↦ (hitSet_subset _ _ _ ht).1⟩ hmem)
      (le_csInf hne fun t ht ↦ ?_)
    by_contra hlt
    push Not at hlt
    obtain ⟨htI, hbt, j, hj⟩ := (hitSet_gmax_iff z b t).mp ht
    have hneg := s.earliest a i he t hbt hlt j
    have hq : 0 ≤ residualGuard 0 (fun t ↦ G (Set.IccExtend H.2 z t)) t j := by
      rw [residualGuard_qualifies]
      exact ⟨by simpa using htI.1, by rw [IccExtend_eq z htI]; exact hj⟩
    exact absurd hq (not_le.mpr hneg)
  · rw [evalAt_eq z haI, ← IccExtend_eq z haI]
    have hq : ∀ j, 0 ≤ G (Set.IccExtend H.2 z a) j →
        0 ≤ residualGuard 0 (fun t ↦ G (Set.IccExtend H.2 z t)) a j := fun j hj ↦ by
      rw [residualGuard_qualifies]
      exact ⟨by simpa using ha0, hj⟩
    exact ⟨hga.2, fun j hj ↦ s.maximal a i he j (hq j hj),
      fun j hj hs ↦ s.priority a i he j (hq j hj) hs⟩

/-- **A deferred native search has no hit by `H`.** -/
theorem search_event_none (z : C(HorizonTime (H : ℝ), V)) {b : ℝ} {r : ℝ≥0} (hr : r = 0)
    (s : NativeSearch (residualGuard r fun t ↦ G (Set.IccExtend H.2 z t))
      (fun t ↦ S (Set.IccExtend H.2 z t)) b H)
    (he : s.event = none) : hitTime (gmax G) H (z, b) = H + 1 := by
  subst hr
  have hemp : ¬ (hitSet (gmax G) z b).Nonempty := by
    rintro ⟨t, ht⟩
    obtain ⟨htI, hbt, j, hj⟩ := (hitSet_gmax_iff z b t).mp ht
    have hneg := s.deferred he t ⟨hbt, htI.2⟩ j
    have hq : 0 ≤ residualGuard 0 (fun t ↦ G (Set.IccExtend H.2 z t)) t j := by
      rw [residualGuard_qualifies]
      exact ⟨by simpa using htI.1, by rw [IccExtend_eq z htI]; exact hj⟩
    exact absurd hq (not_le.mpr hneg)
  simp only [hitTime, hemp, ↓reduceIte]

/-- No hit at or after a release past `H`. -/
theorem hitTime_of_lt {g : V → ℝ} (P : C(HorizonTime (H : ℝ), V)) {b : ℝ} (hb : (H : ℝ) < b) :
    hitTime g H (P, b) = H + 1 := by
  have hemp : ¬ (hitSet g P b).Nonempty := by
    rintro ⟨t, htI, hbt, _⟩
    linarith [htI.2]
  simp only [hitTime, hemp, ↓reduceIte]

/-- **Paths agreeing up to the first hit of one have the same first hit.** -/
theorem hitTime_congr {g : V → ℝ} (hg : Continuous g) {P Q : C(HorizonTime (H : ℝ), V)} {b : ℝ}
    (hPQ : ∀ t : HorizonTime (H : ℝ), (t : ℝ) ≤ hitTime g H (Q, b) → P t = Q t) :
    hitTime g H (P, b) = hitTime g H (Q, b) := by
  by_cases hne : (hitSet g Q b).Nonempty
  · set a := sInf (hitSet g Q b)
    have ha := sInf_mem_hitSet hg hne
    have hQa : hitTime g H (Q, b) = a := by simp only [hitTime, hne, ↓reduceIte]; rfl
    obtain ⟨haI, hba, hga⟩ := ha
    have hmemP : a ∈ hitSet g P b := ⟨haI, hba, by rw [hPQ ⟨a, haI⟩ (by rw [hQa])]; exact hga⟩
    have hneP : (hitSet g P b).Nonempty := ⟨a, hmemP⟩
    rw [hQa]
    simp only [hitTime, hneP, ↓reduceIte]
    refine le_antisymm (csInf_le ⟨0, fun _ ht ↦ (hitSet_subset _ _ _ ht).1⟩ hmemP)
      (le_csInf hneP fun t ⟨htI, hbt, hgt⟩ ↦ ?_)
    by_contra hlt
    push Not at hlt
    have hmQ : t ∈ hitSet g Q b :=
      ⟨htI, hbt, by rw [← hPQ ⟨t, htI⟩ (by rw [hQa]; exact hlt.le)]; exact hgt⟩
    exact absurd (csInf_le ⟨0, fun _ ht ↦ (hitSet_subset _ _ _ ht).1⟩ hmQ) (not_le.mpr hlt)
  · have hQ : hitTime g H (Q, b) = H + 1 := by simp only [hitTime, hne, ↓reduceIte]
    have hall : ∀ t : HorizonTime (H : ℝ), P t = Q t := fun t ↦
      hPQ t (by rw [hQ]; linarith [t.2.2])
    have hneP : ¬ (hitSet g P b).Nonempty := by
      rintro ⟨t, htI, hbt, hgt⟩
      exact hne ⟨t, htI, hbt, by rw [← hall]; exact hgt⟩
    rw [hQ]
    simp only [hitTime, hneP, ↓reduceIte]

end
end MindFormal.A1067NativeFlowKernel
