/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1067NativeFlowKernel.Baire
import MindFormal.Tools.Skorokhod
import Mathlib.Topology.ContinuousMap.Compact
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! **Closed-guard hits and the priority selector on continuous paths** (P3-12 §1.2–§1.3,
P3-61 C.3). On continuous paths `p : [0, H] → V` with a continuous guard `g : V → ℝ`, the first time
at or after a release `b` with `g (p t) ≥ 0`, with sentinel `H + 1` when there is none, is lower
semicontinuous in the path and the release, and so of Baire class one: grazing hits, hits at `0` and
at `H` are retained. Evaluation at a time clamped to `[0, H]` is continuous. The indicator that the
guard is reached on `[0, H]` is the indicator of a closed set, so of class one. For finitely many
labels with continuous guards and scores, the native priority selector (an eligible label with the
largest score, the first in the fixed order among equal scores) has class-one weights: each weight
is a product of indicators of open and closed comparisons, and at a state with an eligible label
the weights are the one-hot vector of the selected label. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open Set Filter Topology

variable {V : Type*} [NormedAddCommGroup V] {H : ℝ}

/-- The hits of the guard at or after the release. -/
def hitSet (g : V → ℝ) (p : C(HorizonTime H, V)) (b : ℝ) : Set ℝ :=
  {t | ∃ ht : t ∈ Icc (0 : ℝ) H, b ≤ t ∧ 0 ≤ g (p ⟨t, ht⟩)}

open Classical in
/-- **The first hit** of the closed guard at or after the release, sentinel `H + 1`. -/
def hitTime (g : V → ℝ) (H : ℝ) (q : C(HorizonTime H, V) × ℝ) : ℝ :=
  if (hitSet g q.1 q.2).Nonempty then sInf (hitSet g q.1 q.2) else H + 1

theorem hitSet_subset (g : V → ℝ) (p : C(HorizonTime H, V)) (b : ℝ) :
    hitSet g p b ⊆ Icc 0 H := fun _ ⟨ht, _⟩ ↦ ht

theorem isClosed_hitSet {g : V → ℝ} (hg : Continuous g) (p : C(HorizonTime H, V)) (b : ℝ) :
    IsClosed (hitSet g p b) := by
  have he : hitSet g p b = Subtype.val '' {t : HorizonTime H | b ≤ (t : ℝ) ∧ 0 ≤ g (p t)} := by
    ext t
    constructor
    · rintro ⟨ht, hb, hg⟩
      exact ⟨⟨t, ht⟩, ⟨hb, hg⟩, rfl⟩
    · rintro ⟨s, ⟨hb, hg⟩, rfl⟩
      exact ⟨s.2, hb, hg⟩
  rw [he]
  refine (IsClosed.isClosedMap_subtype_val isClosed_Icc) _ ?_
  exact (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_const (hg.comp p.continuous))

theorem sInf_mem_hitSet {g : V → ℝ} (hg : Continuous g) {p : C(HorizonTime H, V)} {b : ℝ}
    (hne : (hitSet g p b).Nonempty) : sInf (hitSet g p b) ∈ hitSet g p b :=
  (isClosed_hitSet hg p b).csInf_mem hne ⟨0, fun _ ht ↦ (hitSet_subset g p b ht).1⟩

theorem hitTime_nonneg (g : V → ℝ) (hH : 0 ≤ H) (q : C(HorizonTime H, V) × ℝ) :
    0 ≤ hitTime g H q := by
  unfold hitTime
  split_ifs with hne
  · exact le_csInf hne fun _ ht ↦ (hitSet_subset g q.1 q.2 ht).1
  · linarith

theorem hitTime_le (g : V → ℝ) (q : C(HorizonTime H, V) × ℝ) :
    hitTime g H q ≤ H + 1 := by
  unfold hitTime
  split_ifs with hne
  · obtain ⟨t, ht⟩ := hne
    exact (csInf_le ⟨0, fun _ hs ↦ (hitSet_subset g q.1 q.2 hs).1⟩ ht).trans
      ((hitSet_subset g q.1 q.2 ht).2.trans (by linarith))
  · exact le_rfl

/-- Below the sentinel, a hit by `c` is a hit in the closed time interval up to `c`. -/
theorem hitTime_le_iff {g : V → ℝ} (hg : Continuous g) {q : C(HorizonTime H, V) × ℝ} {c : ℝ}
    (hc : c < H + 1) :
    hitTime g H q ≤ c ↔ ∃ t ∈ hitSet g q.1 q.2, t ≤ c := by
  unfold hitTime
  split_ifs with hne
  · constructor
    · intro h
      exact ⟨_, sInf_mem_hitSet hg hne, h⟩
    · rintro ⟨t, ht, htc⟩
      exact (csInf_le ⟨0, fun _ hs ↦ (hitSet_subset g q.1 q.2 hs).1⟩ ht).trans htc
  · constructor
    · intro h; linarith
    · rintro ⟨t, ht, _⟩; exact absurd ⟨t, ht⟩ hne

/-- **The first hit is lower semicontinuous** in the path and the release. -/
theorem lowerSemicontinuous_hitTime {g : V → ℝ} (hg : Continuous g) :
    LowerSemicontinuous (hitTime g H) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun c ↦ ?_
  rcases lt_or_ge c (H + 1) with hc | hc
  · have he : hitTime g H ⁻¹' Iic c = Prod.fst '' {w : (C(HorizonTime H, V) × ℝ) × HorizonTime H |
        (w.2 : ℝ) ≤ c ∧ w.1.2 ≤ w.2 ∧ 0 ≤ g (w.1.1 w.2)} := by
      ext q
      simp only [mem_preimage, mem_Iic, mem_image, mem_ofPred_eq]
      rw [hitTime_le_iff hg hc]
      constructor
      · rintro ⟨t, ⟨ht, hb, hgt⟩, htc⟩
        exact ⟨(q, ⟨t, ht⟩), ⟨htc, hb, hgt⟩, rfl⟩
      · rintro ⟨⟨q', s⟩, ⟨hsc, hb, hgs⟩, rfl⟩
        exact ⟨s, ⟨s.2, hb, hgs⟩, hsc⟩
    rw [he]
    refine isClosedMap_fst_of_compactSpace _ ?_
    have hev : Continuous fun w : (C(HorizonTime H, V) × ℝ) × HorizonTime H ↦ w.1.1 w.2 :=
      continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)
    exact (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter
      ((isClosed_le continuous_fst.snd (continuous_subtype_val.comp continuous_snd)).inter
        (isClosed_le continuous_const (hg.comp hev)))
  · have he : hitTime g H ⁻¹' Iic c = univ :=
      eq_univ_of_forall fun q ↦ (hitTime_le g q).trans hc
    rw [he]
    exact isClosed_univ

/-- **The first hit is of Baire class one.** -/
theorem baireClass_hitTime {g : V → ℝ} (hg : Continuous g) (hH : 0 ≤ H) :
    BaireClass 1 (hitTime g H) := by
  have : Nonempty (HorizonTime H) := ⟨⟨0, le_rfl, hH⟩⟩
  exact baireClass_one_of_lsc (lowerSemicontinuous_hitTime hg) (hitTime_nonneg g hH)

/-- Evaluation at a time clamped to `[0, H]`. -/
def evalAt (hH : 0 ≤ H) (p : C(HorizonTime H, V)) (t : ℝ) : V := p (projIcc 0 H hH t)

theorem continuous_evalAt (hH : 0 ≤ H) :
    Continuous fun w : C(HorizonTime H, V) × ℝ ↦ evalAt hH w.1 w.2 := by
  unfold evalAt
  exact continuous_eval.comp
    (continuous_fst.prodMk ((continuous_projIcc (h := hH)).comp continuous_snd))

theorem evalAt_of_mem (hH : 0 ≤ H) (p : C(HorizonTime H, V)) {t : ℝ} (ht : t ∈ Icc 0 H) :
    evalAt hH p t = p ⟨t, ht⟩ := by
  unfold evalAt
  rw [projIcc_of_mem hH ht]

/-- The paths on which the guard is reached somewhere on `[0, H]`. -/
def reachedSet (g : V → ℝ) (H : ℝ) : Set C(HorizonTime H, V) := {p | ∃ t, 0 ≤ g (p t)}

theorem isClosed_reachedSet {g : V → ℝ} (hg : Continuous g) : IsClosed (reachedSet g H) := by
  have he : reachedSet g H =
      Prod.fst '' {w : C(HorizonTime H, V) × HorizonTime H | 0 ≤ g (w.1 w.2)} := by
    ext p
    simp only [reachedSet, mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  rw [he]
  exact isClosedMap_fst_of_compactSpace _
    (isClosed_le continuous_const (hg.comp continuous_eval))

/-- **The indicator that the guard is reached by `H` is of Baire class one.** -/
theorem baireClass_reached {g : V → ℝ} (hg : Continuous g) :
    BaireClass 1 ((reachedSet g H).indicator fun _ ↦ (1 : ℝ)) :=
  baireClass_indicator_closed (isClosed_reachedSet hg)

theorem hitTime_le_H_iff {g : V → ℝ} (hg : Continuous g) (p : C(HorizonTime H, V)) :
    hitTime g H (p, 0) ≤ H ↔ p ∈ reachedSet g H := by
  rw [hitTime_le_iff hg (by linarith)]
  constructor
  · rintro ⟨t, ⟨ht, _, hgt⟩, _⟩
    exact ⟨⟨t, ht⟩, hgt⟩
  · rintro ⟨t, hgt⟩
    exact ⟨t, ⟨t.2, t.2.1, hgt⟩, t.2.2⟩

/-! ### The priority selector -/

section Selector

variable {N : ℕ}

open Classical in
/-- **The native priority weight of label `i`**: `i` is eligible, every eligible earlier label has a
strictly smaller score, and every eligible later label a score at most `i`'s. -/
def priorityWeight (G S : V → Fin N → ℝ) (v : V) (i : Fin N) : ℝ :=
  (if 0 ≤ G v i then 1 else 0) *
    ((∏ j ∈ Finset.univ.filter (· < i), (if G v j < 0 ∨ S v j < S v i then 1 else 0)) *
      ∏ j ∈ Finset.univ.filter (i < ·), (if G v j < 0 ∨ S v j ≤ S v i then 1 else 0))

/-- The selected label: eligible, with the largest eligible score, first among equal scores. -/
def PrioritySelected (G S : V → Fin N → ℝ) (v : V) (i : Fin N) : Prop :=
  0 ≤ G v i ∧ (∀ j, 0 ≤ G v j → S v j ≤ S v i) ∧ ∀ j, 0 ≤ G v j → S v j = S v i → i ≤ j

theorem prioritySelected_iff (G S : V → Fin N → ℝ) (v : V) (i : Fin N) :
    PrioritySelected G S v i ↔ 0 ≤ G v i ∧ (∀ j < i, G v j < 0 ∨ S v j < S v i) ∧
      ∀ j, i < j → G v j < 0 ∨ S v j ≤ S v i := by
  constructor
  · rintro ⟨hi, hmax, hpri⟩
    refine ⟨hi, fun j hj ↦ ?_, fun j _ ↦ ?_⟩
    · by_contra hc
      push Not at hc
      have := hmax j hc.1
      have heq : S v j = S v i := le_antisymm this hc.2
      exact absurd (hpri j hc.1 heq) (not_le.mpr hj)
    · by_cases hj : 0 ≤ G v j
      · exact Or.inr (hmax j hj)
      · exact Or.inl (not_le.mp hj)
  · rintro ⟨hi, hlt, hgt⟩
    refine ⟨hi, fun j hj ↦ ?_, fun j hj hs ↦ ?_⟩
    · rcases lt_trichotomy j i with h | h | h
      · rcases hlt j h with h' | h'
        · exact absurd hj (not_le.mpr h')
        · exact h'.le
      · rw [h]
      · rcases hgt j h with h' | h'
        · exact absurd hj (not_le.mpr h')
        · exact h'
    · by_contra hc
      push Not at hc
      rcases hlt j hc with h' | h'
      · exact absurd hj (not_le.mpr h')
      · exact absurd hs h'.ne

open Classical in
theorem priorityWeight_eq (G S : V → Fin N → ℝ) (v : V) (i : Fin N) :
    priorityWeight G S v i = if PrioritySelected G S v i then 1 else 0 := by
  classical
  rw [prioritySelected_iff]
  unfold priorityWeight
  by_cases hi : 0 ≤ G v i
  · by_cases hlt : ∀ j < i, G v j < 0 ∨ S v j < S v i
    · by_cases hgt : ∀ j, i < j → G v j < 0 ∨ S v j ≤ S v i
      · have h1 : (∏ j ∈ Finset.univ.filter (· < i),
            (if G v j < 0 ∨ S v j < S v i then (1 : ℝ) else 0)) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by simp [hlt j (Finset.mem_filter.mp hj).2]
        have h2 : (∏ j ∈ Finset.univ.filter (i < ·),
            (if G v j < 0 ∨ S v j ≤ S v i then (1 : ℝ) else 0)) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by simp [hgt j (Finset.mem_filter.mp hj).2]
        have hc : 0 ≤ G v i ∧ (∀ j < i, G v j < 0 ∨ S v j < S v i) ∧
            ∀ j, i < j → G v j < 0 ∨ S v j ≤ S v i := ⟨hi, hlt, hgt⟩
        rw [h1, h2, if_pos hi, if_pos hc]
        norm_num
      · have hgt' := hgt
        push Not at hgt'
        obtain ⟨j, hij, hj⟩ := hgt'
        have h2 : (∏ j ∈ Finset.univ.filter (i < ·),
            (if G v j < 0 ∨ S v j ≤ S v i then (1 : ℝ) else 0)) = 0 :=
          Finset.prod_eq_zero (i := j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
            (by simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_lt, not_le]
                exact ⟨hj.1, hj.2⟩)
        rw [h2]
        simp [hgt]
    · have hlt' := hlt
      push Not at hlt'
      obtain ⟨j, hji, hj⟩ := hlt'
      have h1 : (∏ j ∈ Finset.univ.filter (· < i),
          (if G v j < 0 ∨ S v j < S v i then (1 : ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero (i := j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩)
          (by simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_lt]
              exact ⟨hj.1, hj.2⟩)
      rw [h1]
      simp [hlt]
  · simp [hi]

/-- The selected label is unique. -/
theorem prioritySelected_unique {G S : V → Fin N → ℝ} {v : V} {i j : Fin N}
    (hi : PrioritySelected G S v i) (hj : PrioritySelected G S v j) : i = j := by
  have h1 := hi.2.1 j hj.1
  have h2 := hj.2.1 i hi.1
  have heq : S v j = S v i := le_antisymm h1 h2
  exact le_antisymm (hi.2.2 j hj.1 heq) (hj.2.2 i hi.1 heq.symm)

/-- A state with an eligible label has a selected label. -/
theorem exists_prioritySelected (G S : V → Fin N → ℝ) {v : V} (h : ∃ i, 0 ≤ G v i) :
    ∃ i, PrioritySelected G S v i := by
  classical
  set E := Finset.univ.filter fun j ↦ 0 ≤ G v j
  have hne : E.Nonempty := by
    obtain ⟨i, hi⟩ := h; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨k, hk, hkmax⟩ := E.exists_max_image (S v) hne
  set tied := E.filter fun j ↦ S v j = S v k
  have htied : tied.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  have hi := Finset.mem_filter.mp (Finset.min'_mem tied htied)
  refine ⟨tied.min' htied, (Finset.mem_filter.mp hi.1).2, fun j hj ↦ ?_, fun j hj hs ↦ ?_⟩
  · rw [hi.2]; exact hkmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  · exact Finset.min'_le tied j (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hs.trans hi.2⟩)

theorem baireClass_ite_closed {P : V → Prop} [DecidablePred P] (hP : IsClosed {v | P v}) :
    BaireClass 1 (fun v ↦ if P v then (1 : ℝ) else 0) := by
  have h := baireClass_indicator_closed hP
  have he : ({v | P v}.indicator fun _ ↦ (1 : ℝ)) = fun v ↦ if P v then (1 : ℝ) else 0 := by
    funext v; by_cases hv : P v <;> simp [hv]
  rwa [he] at h

theorem baireClass_ite_open {P : V → Prop} [DecidablePred P] (hP : IsOpen {v | P v}) :
    BaireClass 1 (fun v ↦ if P v then (1 : ℝ) else 0) := by
  have h := baireClass_indicator_open hP
  have he : ({v | P v}.indicator fun _ ↦ (1 : ℝ)) = fun v ↦ if P v then (1 : ℝ) else 0 := by
    funext v; by_cases hv : P v <;> simp [hv]
  rwa [he] at h

/-- **The priority weights are of Baire class one.** -/
theorem baireClass_priorityWeight {G S : V → Fin N → ℝ} (hG : Continuous G) (hS : Continuous S)
    (i : Fin N) : BaireClass 1 (fun v ↦ priorityWeight G S v i) := by
  classical
  have hGc : ∀ j, Continuous fun v ↦ G v j := fun j ↦ (continuous_apply j).comp hG
  have hSc : ∀ j, Continuous fun v ↦ S v j := fun j ↦ (continuous_apply j).comp hS
  unfold priorityWeight
  refine (baireClass_ite_closed (P := fun v ↦ 0 ≤ G v i)
    (isClosed_le continuous_const (hGc i))).mul
    ((BaireClass.finset_prod _ fun j _ ↦ baireClass_ite_open
      (P := fun v ↦ G v j < 0 ∨ S v j < S v i)
      ((isOpen_lt (hGc j) continuous_const).union (isOpen_lt (hSc j) (hSc i)))).mul
    (BaireClass.finset_prod _ fun j _ ↦ ?_))
  have h1 := baireClass_ite_open (P := fun v ↦ G v j < 0) (isOpen_lt (hGc j) continuous_const)
  have h2 := baireClass_ite_closed (P := fun v ↦ S v j ≤ S v i) (isClosed_le (hSc j) (hSc i))
  have he : (fun v ↦ if G v j < 0 ∨ S v j ≤ S v i then (1 : ℝ) else 0) =
      fun v ↦ max (if G v j < 0 then (1 : ℝ) else 0) (if S v j ≤ S v i then 1 else 0) := by
    funext v
    by_cases ha : G v j < 0 <;> by_cases hb : S v j ≤ S v i <;> simp [ha, hb]
  rw [he]
  exact h1.maxOf h2

end Selector

end
end MindFormal.A1067NativeFlowKernel
