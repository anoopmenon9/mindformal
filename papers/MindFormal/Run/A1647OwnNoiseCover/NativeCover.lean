/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.NativeRun
import MindFormal.Run.A1029AttentionTiming.Clock
import MindFormal.Tools.A699Shared.CutFiltration

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory GroupsWorld A699Shared A1029AttentionTiming
  BrownianFiltration
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ}
  {T Λ : Type*} [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Run hB N n T Λ)

abbrev focusSlot (H : ℝ≥0) (k : ℕ) (ω : Ω) : ActionSlot (Fin N) :=
  (E.observed.records H ω () true).val.val k

private theorem focusSlot_measurable (H : ℝ≥0) (k : ℕ) :
    Measurable[ℱ H] (focusSlot E H k) :=
  (measurable_pi_apply k).comp (measurable_subtype_coe.comp (measurable_subtype_coe.comp
    ((measurable_pi_apply true).comp ((measurable_pi_apply ()).comp
      (E.observed.measurable_records H)))))

private theorem focusSlot_restrict {S H : ℝ≥0} (hSH : S ≤ H) (ω : Ω) (k : ℕ) :
    focusSlot E S k ω =
      if MindFormal.slotTime (focusSlot E H k ω) ≤ (S : WithTop ℝ≥0) then focusSlot E H k ω
      else emptyActionSlot (Fin N) := by
  classical
  change ((E.observed.records S ω () true).val).val k = _
  rw [E.records_restrict hSH ω (), cutClocks, censorHistory_val]

/-- All labels have a native timed focus slot inside the closed calendar window. -/
def coveredWithin (τ : Ω → ℝ≥0) (r : ℝ≥0) : Set Ω :=
  {ω | ∀ j : Fin N, ∃ k : ℕ, (focusSlot E (τ ω + r) k ω).2 = Sum.inl j ∧
    (focusSlot E (τ ω + r) k ω).1 ∈ Icc (τ ω : ℝ) ((τ ω : ℝ) + r)}

private theorem focusSlot_spec {S H : ℝ≥0} (hSH : S ≤ H) (ω : Ω) (k : ℕ)
    (j : Fin N) {s t : ℝ} (ht : t ≤ S) :
    ((focusSlot E H k ω).2 = Sum.inl j ∧ (focusSlot E H k ω).1 ∈ Icc s t) ↔
      ((focusSlot E S k ω).2 = Sum.inl j ∧ (focusSlot E S k ω).1 ∈ Icc s t) := by
  rw [focusSlot_restrict E hSH ω k]
  split_ifs with hs
  · rfl
  · refine iff_of_false (fun h ↦ hs ?_) (by simp [emptyActionSlot])
    exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr (h.2.2.trans ht))

theorem coveredWithin_of_subwindow {τ π : Ω → ℝ≥0} {R r : ℝ≥0} {ω : Ω}
    (hstart : τ ω ≤ π ω) (hend : π ω + r ≤ τ ω + R)
    (h : ω ∈ coveredWithin E π r) : ω ∈ coveredWithin E τ R := by
  intro j
  obtain ⟨k, hs, ht⟩ := h j
  have he := (focusSlot_spec E hend ω k j (by push_cast; rfl)).mpr ⟨hs, ht⟩
  exact ⟨k, he.1, (Icc_subset_Icc (by exact_mod_cast hstart)
    (by exact_mod_cast hend)) he.2⟩

/-- Elapsed time until every label has appeared on the same native calendar. -/
def coverTimeAt (τ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : ω ∈ coveredWithin E τ r), (r : ℝ≥0∞)

theorem coverTimeAt_le {τ : Ω → ℝ≥0} {r : ℝ≥0} {ω : Ω}
    (h : ω ∈ coveredWithin E τ r) : coverTimeAt E τ ω ≤ r :=
  (iInf_le _ r).trans (iInf_le _ h)

/-- The infimum includes its finite endpoint. The finitely many native
slots in a larger window contain an earliest visit for every covered label. -/
theorem coverTimeAt_le_iff {τ : Ω → ℝ≥0} {r : ℝ≥0} {ω : Ω} :
    coverTimeAt E τ ω ≤ r ↔ ω ∈ coveredWithin E τ r := by
  classical
  refine ⟨?_, coverTimeAt_le E⟩
  intro hr j
  have findBelow {u : ℝ≥0} (hu : r < u) :
      ∃ s : ℝ≥0, ω ∈ coveredWithin E τ s ∧ s < u := by
    have h := hr.trans_lt (ENNReal.coe_lt_coe.mpr hu)
    obtain ⟨s, hs⟩ := iInf_lt_iff.mp h
    obtain ⟨hs, hsu⟩ := iInf_lt_iff.mp hs
    exact ⟨s, hs, ENNReal.coe_lt_coe.mp hsu⟩
  let R := r + 1
  let H := τ ω + R
  have hR : r < R := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨s, hs, hsR⟩ := findBelow hR
  let candidates : Set ℕ := {k | (focusSlot E H k ω).2 = Sum.inl j ∧
    (τ ω : ℝ) ≤ (focusSlot E H k ω).1}
  have hfin : candidates.Finite := by
    obtain ⟨m, hm⟩ := ((E.observed.records H ω () true).val).property
    apply (Set.finite_lt_nat m).subset
    intro k hk
    change k < m
    apply lt_of_not_ge
    intro hmk
    have he : focusSlot E H k ω = emptyActionSlot (Fin N) := hm k hmk
    have hl := hk.1
    rw [he] at hl
    exact Sum.inr_ne_inl hl
  have atLarger {v : ℝ≥0} (hv : v ≤ R) (hv' : ω ∈ coveredWithin E τ v) :
      ∃ k ∈ candidates, (focusSlot E H k ω).1 ≤ (τ ω : ℝ) + v := by
    obtain ⟨k, hl, ht⟩ := hv' j
    have he := (focusSlot_spec E (add_le_add le_rfl hv) ω k j
      (by rw [NNReal.coe_add])).mpr ⟨hl, ht⟩
    exact ⟨k, ⟨he.1, he.2.1⟩, he.2.2⟩
  obtain ⟨k₀, hk₀, _⟩ := atLarger hsR.le hs
  obtain ⟨k, hk, hmin⟩ := Set.exists_min_image candidates (fun k ↦ (focusSlot E H k ω).1)
    hfin ⟨k₀, hk₀⟩
  have hkr : (focusSlot E H k ω).1 ≤ (τ ω : ℝ) + r := by
    by_contra! hbad
    let d := ((focusSlot E H k ω).1 - (τ ω : ℝ)).toNNReal
    have hd : (d : ℝ) = (focusSlot E H k ω).1 - (τ ω : ℝ) :=
      Real.coe_toNNReal _ (sub_nonneg.mpr hk.2)
    have hrd : r < d := NNReal.coe_lt_coe.mp (by rw [hd]; linarith)
    obtain ⟨v, hv, hvm⟩ := findBelow (lt_min hR hrd)
    obtain ⟨l, hl, hlt⟩ := atLarger (hvm.le.trans (min_le_left _ _)) hv
    have hlt' : (v : ℝ) < d :=
      NNReal.coe_lt_coe.mpr (hvm.trans_le (min_le_right _ _))
    rw [hd] at hlt'
    linarith only [hmin l hl, hlt, hlt']
  have he := (focusSlot_spec E (add_le_add le_rfl hR.le) ω k j
    (by rw [NNReal.coe_add])).mp ⟨hk.1, hk.2, hkr⟩
  exact ⟨k, he.1, he.2⟩

/-- The native IV winner computed from the actual state. -/
def focusWinner (ω : Ω) (t : ℝ) (j : Fin N) : Prop :=
  let z := physicalRetract (E.observed.path () t.toNNReal ω)
  NativeWinner ((mind E).reads.guards true z) ((mind E).reads.scores true z) j

theorem strict_winner (F : (Fin n → T → ℝ) → ℝ) (ω : Ω) (t : ℝ) (j : Fin N)
    (hphys : PhysicalMindState (E.observed.path () t.toNNReal ω))
    (hY : ∀ z, (mind E).reads.attention z = z.val.1 + F z.val.2)
    (haw : (mind E).reads.awarenessBar ≤ act E j t.toNNReal ω)
    (hι : (mind E).reads.attentionBar ≤ act E j t.toNNReal ω +
      F (mindValue (E.observed.path () t.toNNReal ω) j))
    (hgap : ∀ i, i ≠ j → act E i t.toNNReal ω +
      F (mindValue (E.observed.path () t.toNNReal ω) i) <
        act E j t.toNNReal ω + F (mindValue (E.observed.path () t.toNNReal ω) j)) :
    focusWinner E ω t j := by
  have hret : physicalRetract (E.observed.path () t.toNNReal ω) =
      ⟨E.observed.path () t.toNNReal ω, hphys⟩ :=
    Subtype.ext (physicalRetract_of_physical hphys)
  have hs (i : Fin N) : (mind E).reads.scores true
      (physicalRetract (E.observed.path () t.toNNReal ω)) i =
      act E i t.toNNReal ω + F (mindValue (E.observed.path () t.toNNReal ω) i) := by
    rw [hret]
    exact hY _
  refine ⟨?_, fun i _ ↦ ?_, fun i _ he ↦ ?_⟩
  · rw [hret]
    change 0 ≤ min (act E j t.toNNReal ω - (mind E).reads.awarenessBar)
      ((mind E).reads.attention (physicalReadState j ⟨_, hphys⟩) - (mind E).reads.attentionBar)
    rw [hY]
    exact le_min (sub_nonneg.mpr haw) (sub_nonneg.mpr hι)
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [hs, hs]
      exact (hgap i hij).le
  · change (mind E).reads.scores true _ i = (mind E).reads.scores true _ j at he
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [hs, hs] at he
      exact ((hgap i hij).ne he).elim

/-- A closed plateau lasting the native pause selects its strict winner in a
timed slot. The first search uses the actual inherited release, and every
subsequent search uses its actual predecessor's time. -/
theorem plateau_select (ω : Ω) {p : ℝ} (hp : 0 ≤ p) {H : ℝ≥0} {j : Fin N}
    (hH : p + (mind E).pause true ≤ H)
    (hcarry : (E.observed.release () ω true : ℝ) ≤ (mind E).pause true)
    (hw : ∀ t ∈ Icc p (p + (mind E).pause true), focusWinner E ω t j) :
    ∃ k t, focusSlot E H k ω = (t, Sum.inl j) ∧ t ∈ Icc p (p + (mind E).pause true) := by
  classical
  set ρ := (mind E).pause true
  have hρ : 0 < ρ := E.observed.pause_positive () true
  let r := E.observed.release () ω
  let z := processPath (E.observed.continuous ()) H ω
  let g := fun t ↦ (mind E).reads.guards true ((retractPath z).IccExtend H.coe_nonneg t)
  let f := fun t ↦ (mind E).reads.scores true ((retractPath z).IccExtend H.coe_nonneg t)
  let S := carriedPathSchedule (mind E).reads (mind E).pause
    (E.observed.pause_positive ()) r H.coe_nonneg z true
  have hearly : ∃ k, ¬ ∃ t i, (S.search k).event = some (t, i) ∧ t < p := by
    refine ⟨⌊p / ρ⌋₊ + 1, fun ⟨t, i, he, ht⟩ ↦ ?_⟩
    have hl := native_event_time_lower S _ t i he
    have hq : p / ρ < (⌊p / ρ⌋₊ + 1 : ℕ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have hb : p < ((⌊p / ρ⌋₊ + 1 : ℕ) : ℝ) * ρ := (div_lt_iff₀ hρ).mp hq
    change ((⌊p / ρ⌋₊ + 1 : ℕ) : ℝ) * ρ ≤ t at hl
    linarith
  let k := Nat.find hearly
  have hk := Nat.find_spec hearly
  have hrel : S.release k ≤ p + ρ := by
    cases h : k with
    | zero =>
      rw [S.initial_release]
      linarith
    | succ l =>
      obtain ⟨t, i, he, ht⟩ := not_not.mp (Nat.find_min hearly (show l < k by omega))
      rw [S.next_release l t i he]
      linarith
  let v := max p (max (S.release k) (r true : ℝ))
  have hv : v ∈ Icc p (p + ρ) :=
    ⟨le_max_left _ _, max_le (by linarith) (max_le hrel (by dsimp [r]; linarith))⟩
  have hvrel : S.release k ≤ v := (le_max_left _ _).trans (le_max_right _ _)
  have hvr : (r true : ℝ) ≤ v := (le_max_right _ _).trans (le_max_right _ _)
  have hx (t : ℝ) (ht : t ∈ Icc p (p + ρ)) :
      NativeWinner (g t) (f t) j := by
    have ht' : t ∈ Icc 0 (H : ℝ) := ⟨hp.trans ht.1, ht.2.trans hH⟩
    have hz := Set.IccExtend_val H.coe_nonneg (retractPath z) ⟨t, ht'⟩
    dsimp only [g, f]
    simp only [ContinuousMap.coe_IccExtend]
    rw [hz]
    exact hw t ht
  have hq : 0 ≤ residualGuard (r true) g v j :=
    le_min (hx v hv).1 (sub_nonneg.mpr hvr)
  cases he : (S.search k).event with
  | none =>
    exact absurd hq (not_le.mpr ((S.search k).deferred he v ⟨hvrel, hv.2.trans hH⟩ j))
  | some p' =>
    obtain ⟨t, i⟩ := p'
    have ht : t ∈ Icc p (p + ρ) := by
      refine ⟨le_of_not_gt (fun h ↦ hk ⟨t, i, he, h⟩), ?_⟩
      exact (le_of_not_gt (fun h ↦ not_le.mpr
        ((S.search k).earliest t i he v hvrel h j) hq)).trans hv.2
    have hwi := wins_of_event S he
    have hrt : (r true : ℝ) ≤ t := by
      have hr : 0 ≤ min (g t i) (t - r true) := hwi.1
      exact sub_nonneg.mp (hr.trans (min_le_right _ _))
    have hwt : NativeWinner (residualGuard (r true) g t) (f t) j :=
      ⟨le_min (hx t ht).1 (sub_nonneg.mpr hrt),
        fun l hl ↦ (hx t ht).2.1 l (hl.trans (min_le_left _ _)),
        fun l hl ↦ (hx t ht).2.2 l (hl.trans (min_le_left _ _))⟩
    have hij := nativeWinner_unique hwi hwt
    subst i
    refine ⟨k, t, ?_, ht⟩
    change (carriedPathRecord _ _ _ r H.coe_nonneg z true).val k = _
    rw [carriedPathRecord_val, show ((S.search k).event = some (t, j)) from he]

local instance focusLabelSingletons : MeasurableSingletonClass (Fin N ⊕ Unit) :=
  ⟨fun z ↦ by
    cases z with
    | inl i => simpa only [image_singleton] using (measurableSet_singleton i).inl_image
    | inr u => simpa only [image_singleton] using (measurableSet_singleton u).inr_image⟩

variable {τ : Ω → ℝ≥0}

/-- With a finite stopping origin, the event that all contents were selected
in the window belongs to the original information at its right endpoint. -/
theorem coveredWithin_measurable
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (r : ℝ≥0) :
    MeasurableSet[cutFiltration hτ r] (coveredWithin E τ r) := by
  have hstop := cut_add_stopping hτ r
  have hc (H : ℝ≥0) : MeasurableSet[ℱ H]
      (coveredWithin E τ r ∩ {ω | τ ω + r ≤ H}) := by
    let v (ω : Ω) : ℝ := (min (τ ω) H : ℝ≥0)
    have hv : Measurable[ℱ H] v := by
      change Measurable[ℱ H] (fun ω ↦ (min (τ ω) H : ℝ≥0).val)
      have h := (hτ.min_const H).measurable_of_le (fun _ ↦ min_le_right _ _)
      simpa only [← WithTop.coe_min, WithTop.untopD_coe] using (h.untopD 0).subtype_coe
    have hhit : MeasurableSet[ℱ H] {ω | ∀ j : Fin N, ∃ k : ℕ,
        (focusSlot E H k ω).2 = Sum.inl j ∧
          (focusSlot E H k ω).1 ∈ Icc (v ω) (v ω + r)} := by
      simp only [ofPred_forall, ofPred_exists, ofPred_and, mem_Icc]
      exact MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun k ↦
        (measurableSet_eq_fun (focusSlot_measurable E H k).snd measurable_const).inter
          ((measurableSet_le hv (focusSlot_measurable E H k).fst).inter
            (measurableSet_le (focusSlot_measurable E H k).fst (hv.add_const _)))
    have hdate : MeasurableSet[ℱ H] {ω | τ ω + r ≤ H} := by
      simpa only [WithTop.coe_le_coe] using hstop H
    convert hhit.inter hdate using 1
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine and_congr_left fun hω ↦ ?_
    have he : v ω = (τ ω : ℝ) :=
      congrArg NNReal.toReal (min_eq_left ((le_self_add (a := τ ω) (b := r)).trans hω))
    rw [he]
    exact forall_congr' fun j ↦ exists_congr fun k ↦
      (focusSlot_spec E hω ω k j (by rw [NNReal.coe_add])).symm
  change MeasurableSet[hstop.measurableSpace] _
  rw [hstop.measurableSet]
  refine ⟨?_, fun H ↦ by simpa only [WithTop.coe_le_coe] using hc H⟩
  have he : coveredWithin E τ r =
      ⋃ k : ℕ, coveredWithin E τ r ∩ {ω | τ ω + r ≤ (k : ℝ≥0)} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ let ⟨k, hk⟩ := exists_nat_ge (τ ω + r); ⟨k, h, hk⟩, fun ⟨_, h, _⟩ ↦ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun k ↦ le_iSup ℱ (k : ℝ≥0) _ (hc k)

/-- The native cover time is measurable, including paths with no cover.
A countable cofinal family of windows suffices for its strict sublevel sets. -/
theorem coverTimeAt_measurable
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable (coverTimeAt E τ) := by
  apply measurable_of_Iio
  intro a
  let grid (q : ℕ × ℕ) : ℝ≥0 := q.2 / (q.1 + 1)
  have he : coverTimeAt E τ ⁻¹' Iio a =
      ⋃ q : ℕ × ℕ, coveredWithin E τ (grid q) ∩ {ω | (grid q : ℝ≥0∞) < a} := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      change (⨅ (r : ℝ≥0) (_ : ω ∈ coveredWithin E τ r), (r : ℝ≥0∞)) < a at h
      obtain ⟨r, hr⟩ := iInf_lt_iff.mp h
      obtain ⟨hrc, hra⟩ := iInf_lt_iff.mp hr
      have hlim := (ENNReal.continuous_coe.tendsto r).comp (tendsto_upperTime r)
      obtain ⟨q, hq⟩ := (hlim.eventually (gt_mem_nhds hra)).exists
      refine ⟨(q, upperIndex q r), ?_, hq⟩
      exact coveredWithin_of_subwindow E le_rfl (add_le_add le_rfl (le_upperTime q r)) hrc
    · rintro ⟨q, hq, ha⟩
      exact (coverTimeAt_le E hq).trans_lt ha
  rw [he]
  exact MeasurableSet.iUnion fun q ↦
    ((cutFiltration hτ).le _ _ (coveredWithin_measurable E hτ (grid q))).inter
      (MeasurableSet.const _)

end
end MindFormal.A1647OwnNoiseCover
