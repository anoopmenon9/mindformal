/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.G01Records

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover.G01

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A771GlobalWellPosed
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {G : EquationGround Ω J} {I : EquationInstance N n T Λ J}
  (S : EquationStart G N n T Λ) (A : InstanceAdmission I)
  (hG : CompletedEquationGround G) (U : ConstructedWorld I G)
  [G.filtration.IsRightContinuous]

local instance : IsProbabilityMeasure G.μ := G.probability

private def ordinaryFloor : ProductRange (CoordinateIndex (Fin N) n T Λ) where
  lower := floorRanges.lower
  upper _ := none
  anchor _ := 0
  width := by simp
  anchor_lower := floorRanges.lower_nonpos
  anchor_upper := by simp

omit [Fintype T] [Fintype Λ] in
private theorem activity_coordinate {c : CoordinateIndex (Fin N) n T Λ} (hc : mindFloor c = true) :
    ∃ i : Fin N, c = .inr (.inl i) := by
  rcases c with ij | i | ibt | il
  · cases hc
  · exact ⟨i, rfl⟩
  · cases hc
  · cases hc

private theorem point_mono (H : ℝ≥0) : Monotone (horizonPoint H) :=
  fun _ _ h ↦ NNReal.coe_le_coe.mpr (min_le_min_right H h)

omit [G.filtration.IsRightContinuous] in
/-- Reflection from the original level solutions passes to the common
global push, on every finite interval. -/
private theorem push_properties :
    ∀ᵐ ω ∂G.μ,
      (∀ c, mindFloor c = false → ∀ t, push S A hG U t ω c = 0) ∧
      push S A hG U 0 ω = 0 ∧
      (∀ i : Fin N, Monotone fun t ↦ push S A hG U t ω (.inr (.inl i))) ∧
      ∀ (i : Fin N) (s t : ℝ≥0), s ≤ t →
        (∀ v ∈ Icc s t, 0 < path S A hG U v ω (.inr (.inl i))) →
        push S A hG U s ω (.inr (.inl i)) = push S A hG U t ω (.inr (.inl i)) := by
  have hw (k : ℕ) := push_spec (continuousPath S A hG U) (adaptedPath S A hG U)
    (runLevel_ranges S A hG U k k) (fun ω ↦ (S.state ω).property)
    ((globalRun_isOwnRun S A hG U).solves k k)
  filter_upwards [ae_all_iff.mpr hw, push_local S A hG U, coverage S A hG U]
    with ω hw hp hc
  have onLevel (k : ℕ) (t : ℝ≥0) (ht : t ≤ cutoff S A hG U k ω) :=
    (hw k).choose_spec.1 t ((WithTop.coe_le_coe.mpr ht).trans (cutoff_exit S A hG U k ω))
      (ht.trans (cutoff_le S A hG U k ω))
  have coord (k : ℕ) (t : ℝ≥0) (ht : t ≤ cutoff S A hG U k ω) (i : Fin N) :
      push S A hG U t ω (.inr (.inl i)) =
        floorRegulator (pathCoordinate (toHorizon (k : ℝ≥0)
          (fun u ↦ free S A hG U k u ω) (hw k).choose) (.inr (.inl i)))
          (horizonPoint (k : ℝ≥0) t) :=
    (congrFun (hp k t ht) _).trans ((onLevel k t ht).2 i)
  have habsent (c) (h : mindFloor c = false) (t : ℝ≥0) : push S A hG U t ω c = 0 := by
    obtain ⟨k, hk⟩ := hc t
    exact (congrFun (hp k t hk) c).trans ((onLevel k t hk).1 c h)
  refine ⟨habsent, ?_, ?_, ?_⟩
  · funext c
    cases h : mindFloor c with
    | false => exact habsent c h 0
    | true =>
      obtain ⟨i, rfl⟩ := activity_coordinate h
      rw [coord 0 0 zero_le i]
      have hpoint : horizonPoint ((0 : ℕ) : ℝ≥0) 0 =
          ⟨0, le_rfl, NNReal.coe_nonneg ((0 : ℕ) : ℝ≥0)⟩ := by
        apply Subtype.ext
        change ((min 0 ((0 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = 0
        rw [min_eq_left zero_le, NNReal.coe_zero]
      rw [hpoint]
      exact ((hw 0).choose_spec.2 i).2.2.1
  · intro i s t hst
    obtain ⟨k, hk⟩ := hc t
    change push S A hG U s ω (.inr (.inl i)) ≤ push S A hG U t ω (.inr (.inl i))
    rw [coord k s (hst.trans hk) i, coord k t hk i]
    exact ((hw k).choose_spec.2 i).2.1 (point_mono k hst)
  · intro i s t hst hpos
    obtain ⟨k, hk⟩ := hc t
    rw [coord k s (hst.trans hk) i, coord k t hk i]
    apply ((hw k).choose_spec.2 i).2.2.2 _ _ (point_mono k hst)
    intro q hq
    have hsk : s ≤ (k : ℝ≥0) := hst.trans (hk.trans (cutoff_le S A hG U k ω))
    have htk : t ≤ (k : ℝ≥0) := hk.trans (cutoff_le S A hG U k ω)
    let v := Real.toNNReal (q : ℝ)
    have hv : v ∈ Icc s t := by
      have hqs := hq.1
      have hqt := hq.2
      change ((min s (k : ℝ≥0) : ℝ≥0) : ℝ) ≤ (q : ℝ) at hqs
      change (q : ℝ) ≤ ((min t (k : ℝ≥0) : ℝ≥0) : ℝ) at hqt
      rw [min_eq_left hsk] at hqs
      rw [min_eq_left htk] at hqt
      exact ⟨by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hqs,
        by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hqt⟩
    have hqv : horizonPoint (k : ℝ≥0) v = q := by
      apply Subtype.ext
      change ((min v (k : ℝ≥0) : ℝ≥0) : ℝ) = q
      rw [min_eq_left (hv.2.trans htk), Real.coe_toNNReal _ q.property.1]
    have hrep : localPush S A hG U k v ω (.inr (.inl i)) =
        floorRegulator (pathCoordinate (toHorizon (k : ℝ≥0)
          (fun u ↦ free S A hG U k u ω) (hw k).choose) (.inr (.inl i)))
          (horizonPoint (k : ℝ≥0) v) := (onLevel k v (hv.2.trans hk)).2 i
    rw [hqv] at hrep
    change 0 < free S A hG U k v ω (.inr (.inl i)) +
      floorRegulator (pathCoordinate (toHorizon (k : ℝ≥0)
        (fun u ↦ free S A hG U k u ω) (hw k).choose) (.inr (.inl i))) q
    rw [← hrep]
    have hsum : free S A hG U k v ω (.inr (.inl i)) +
        localPush S A hG U k v ω (.inr (.inl i)) = path S A hG U v ω (.inr (.inl i)) := by
      change free S A hG U k v ω (.inr (.inl i)) +
        (path S A hG U v ω (.inr (.inl i)) - free S A hG U k v ω (.inr (.inl i))) =
          path S A hG U v ω (.inr (.inl i))
      ring
    rw [hsum]
    exact hpos v hv

def normal : (observed S A hG U).NormalPush where
  range _ := ordinaryFloor
  lower _ := push S A hG U
  upper _ _ _ := 0
  lower_adapted _ := push_adapted S A hG U
  upper_adapted _ _ := stronglyMeasurable_const
  lower_continuous _ := push_continuous S A hG U
  upper_continuous _ _ := continuous_const
  lower_monotone := (push_properties S A hG U).mono fun ω h _ c ↦ by
    cases hc : mindFloor c with
    | false =>
      intro s t _
      change push S A hG U s ω c ≤ push S A hG U t ω c
      rw [h.1 c hc s, h.1 c hc t]
    | true =>
      obtain ⟨i, rfl⟩ := activity_coordinate hc
      exact h.2.2.1 i
  upper_monotone := .of_forall fun _ _ _ ↦ monotone_const
  zero := (push_properties S A hG U).mono fun _ h _ ↦ ⟨h.2.1, rfl⟩
  net := .of_forall fun _ _ _ ↦ (sub_zero _).symm
  physical_range := (globalRun_physical S A hG U).mono fun ω h _ t c ↦ by
    constructor
    · intro b hb
      change (if mindFloor c then some 0 else none) = some b at hb
      split_ifs at hb with hc
      obtain ⟨i, rfl⟩ := activity_coordinate hc
      obtain rfl := (Option.some.inj hb).symm
      exact (h t).1 i
    · intro b hb
      cases hb
  lower_absent := (push_properties S A hG U).mono fun ω h _ c hc ↦ by
    apply h.1
    change (if mindFloor c then some 0 else none) = none at hc
    cases hmc : mindFloor c <;> simp_all
  upper_absent := .of_forall fun _ _ _ _ _ ↦ rfl
  lower_support := (push_properties S A hG U).mono fun ω h _ c b hb ↦ by
    change (if mindFloor c then some 0 else none) = some b at hb
    split_ifs at hb with hc
    obtain ⟨i, rfl⟩ := activity_coordinate hc
    obtain rfl := (Option.some.inj hb).symm
    exact h.2.2.2 i
  upper_support := .of_forall fun _ _ _ _ hb ↦ by cases hb
  trace_zero := (push_properties S A hG U).mono fun _ h _ t i l ↦ h.1 _ rfl t

end
end MindFormal.A1647OwnNoiseCover.G01
