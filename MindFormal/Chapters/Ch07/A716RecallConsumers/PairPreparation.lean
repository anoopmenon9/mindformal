/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.NativePairing
import MindFormal.Run.A716RecallConsumers.PreparationResidual

/-! The full RC7 nominal path, with its declared activity jump at probe
entry. The solved II/D4 writers retain all signed competing links. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {N n : ℕ} {V Λ J : Type*} [Fintype Λ]
  {I : EquationInstance N n V Λ J} {c i : Fin N} {P : PairingSchedule}
  (C : PairingComparison I c i P)

def pairReference (xh : ℝ) (t : ℝ) : MindState (Fin N) n V Λ :=
  if t = P.prep then C.probeEntry xh else C.path t

theorem pairReference_entry (xh : ℝ) : pairReference C xh P.prep = C.probeEntry xh := by
  simp only [pairReference, ite_true]

theorem pairReference_relation (xh t : ℝ) :
    mindRelation (pairReference C xh t) = mindRelation (C.path t) := by
  unfold pairReference
  split_ifs with ht
  · subst t; rfl
  · rfl

theorem pairReference_trace (xh t : ℝ) :
    mindTrace (pairReference C xh t) = mindTrace (C.path t) := by
  unfold pairReference
  split_ifs with ht
  · subst t; rfl
  · rfl

theorem pairReference_nonneg {xh : ℝ} (hx : 0 ≤ xh) (t : ℝ) (j : Fin N) :
    0 ≤ mindActivity (pairReference C xh t) j := by
  unfold pairReference
  split_ifs
  · change 0 ≤ if j = c then xh else 0
    split_ifs <;> first | exact hx | exact le_rfl
  · rw [C.activity]
    unfold pairActivity
    split_ifs <;> first | exact P.x_pos.le | exact le_rfl

theorem pairReference_bounded {xh : ℝ} (hx : 0 ≤ xh)
    (hxp : P.x ≤ 1 - I.activity.g) (hxh : xh ≤ 1 - I.activity.g)
    (t : ℝ) (j : Fin N) :
    mindActivity (pairReference C xh t) j ∈ Icc 0 (1 - I.activity.g) := by
  refine ⟨pairReference_nonneg C hx t j, ?_⟩
  unfold pairReference
  split_ifs
  · change (if j = c then xh else 0) ≤ _
    split_ifs <;> first | exact hxh | exact sub_nonneg.mpr I.activity.g_lt_one.le
  · rw [C.activity]
    unfold pairActivity
    split_ifs <;> first | exact hxp | exact sub_nonneg.mpr I.activity.g_lt_one.le

theorem pairReference_variation {xh : ℝ} (hx : 0 ≤ xh) (t : ℝ) (j : Fin N) :
    |mindActivity (pairReference C xh t) j - mindActivity (pairReference C xh 0) j| ≤
      2 * P.count * P.x + xh := by
  have hn := pairReference_nonneg C hx t j
  have h0 := pairReference_nonneg C hx 0 j
  have hb (u : ℝ) : mindActivity (pairReference C xh u) j ≤ P.count * P.x + xh := by
    unfold pairReference
    split_ifs
    · change (if j = c then xh else 0) ≤ _
      have hN : 0 ≤ (P.count : ℝ) * P.x := mul_nonneg (Nat.cast_nonneg _) P.x_pos.le
      split_ifs <;> linarith
    · rw [C.activity]
      unfold pairActivity
      split_ifs with hu
      · have hN : (1 : ℝ) ≤ P.count := by
          exact_mod_cast (show 1 ≤ P.count from by obtain ⟨k, hk, _⟩ := hu.2; omega)
        nlinarith [P.x_pos]
      · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) P.x_pos.le) hx
  have h1 := hb t
  have h2 := hb 0
  have hNx : 0 ≤ (P.count : ℝ) * P.x := mul_nonneg (Nat.cast_nonneg _) P.x_pos.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem pairReference_writer_integral (xh t : ℝ) (k : CoordinateIndex (Fin N) n V Λ) :
    (∫ u in (0 : ℝ)..t, assembledDrift I.drift (C.input u) 0 (pairReference C xh u) k) =
      ∫ u in (0 : ℝ)..t, assembledDrift I.drift (C.input u) (C.mode u) (C.path u) k := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(Set.countable_singleton P.prep).ae_notMem volume] with u hu _
  have hne : u ≠ P.prep := by simpa only [mem_singleton_iff] using hu
  simp only [pairReference, hne, ite_false, C.attention_held]

theorem pairReference_relations (xh : ℝ) {t : ℝ} (ht : 0 ≤ t) (j k : Fin N) :
    mindRelation (pairReference C xh t) j k = mindRelation (pairReference C xh 0) j k +
      ∫ u in (0 : ℝ)..t, assembledDrift I.drift (C.input u) 0
        (pairReference C xh u) (.inl (j, k)) := by
  rw [pairReference_relation, pairReference_relation, pairReference_writer_integral]
  exact C.relation t ht j k

theorem pairReference_traces (xh : ℝ) {t : ℝ} (ht : 0 ≤ t) (j : Fin N) (l : Λ) :
    mindTrace (pairReference C xh t) j l = mindTrace (pairReference C xh 0) j l +
      ∫ u in (0 : ℝ)..t, assembledDrift I.drift (C.input u) 0
        (pairReference C xh u) (.inr (.inr (.inr (j, l)))) := by
  rw [pairReference_trace, pairReference_trace, pairReference_writer_integral]
  exact C.trace t ht j l

theorem pairReference_coarse_residual {xh : ℝ} (hx : 0 ≤ xh)
    (hxp : P.x ≤ 1 - I.activity.g) (hxh : xh ≤ 1 - I.activity.g)
    {t : ℝ} (ht : t ∈ Icc 0 P.prep) (j : Fin N) :
    |mindActivity (pairReference C xh t) j - mindActivity (pairReference C xh 0) j -
      ∫ u in (0 : ℝ)..t, assembledDrift I.drift (C.input u) 0
        (pairReference C xh u) (.inr (.inl j))| ≤
      2 * P.count * P.x + xh + I.activity.ν * P.prep * (1 - I.activity.g) :=
  activity_residual_bound I.drift C.input (pairReference C xh)
    (fun t _ j ↦ pairReference_bounded C hx hxp hxh t j)
    (fun t _ j ↦ pairReference_variation C hx t j) ht j

end
end MindFormal.A716RecallConsumers
