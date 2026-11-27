/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.NativeClock
import MindFormal.Run.CompanionAttention.ActivityEnclosure
import MindFormal.Equations.CompanionAttention.FirstSearchBounds

/-! First native attention capture from V2 and V3. State and original-noise
bounds are required only until the first search is interrupted. -/
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def beforeFirst (a : A) (H : ℝ≥0) (ω : Ω) (t : ℝ) : Prop :=
  ∀ u j, ((nativeClock E a H ω true).search 0).event = some (u, j) → t ≤ u

def requiredActivity (a : A) (R : ℝ) : ℝ :=
  max (E.observed.member a).reads.awarenessBar ((E.observed.member a).reads.attentionBar - R)

structure FirstCaptureBudget (a : A) (H : ℝ≥0) (ω : Ω) (i j : Fin (N a))
    (z : ℝ) (Klo Khi Rlo Rhi : Fin (N a) → ℝ) (b d : ℝ) : Prop where
  distinct : j ≠ i
  free : E.observed.release a ω true = 0
  no_old_pulse : ∀ l, E.observed.pulseRemaining a ω l = 0
  noise_nonnegative : 0 ≤ b
  nonnegative : ∀ l, l = i ∨ l = j → 0 ≤ Klo l ∧ 0 ≤ Khi l
  starts : ∀ l, l = i ∨ l = j → mindActivity (E.observed.path a 0 ω) l = z
  rating_order : ∀ l, l = i ∨ l = j → Rlo l ≤ Rhi l
  below : ∀ l, l = i ∨ l = j → z + 4 * b < requiredActivity E a (Rhi l)
  high_target : requiredActivity E a (Rlo i) + 4 * b < Klo i
  deadline : d = referenceLatency (E.observed.member a).activity.ν (Klo i) z
    (requiredActivity E a (Rlo i) + 4 * b)
  horizon : d < H
  low_target : Khi j ≤ requiredActivity E a (Rhi j) - 4 * b ∨
    (requiredActivity E a (Rhi j) - 4 * b < Khi j ∧
      d < referenceLatency (E.observed.member a).activity.ν (Khi j) z
        (requiredActivity E a (Rhi j) - 4 * b))
  bounds : ∀ t ∈ Icc (0 : ℝ) d, beforeFirst E a H ω t → ∀ l, l = i ∨ l = j →
    (Klo l ≤ GivenCompleteHistory.target E.observed a t.toNNReal ω l ∧
      GivenCompleteHistory.target E.observed a t.toNNReal ω l ≤ Khi l) ∧
    (Rlo l ≤ nativeScore E a ω l t.toNNReal -
      mindActivity (E.observed.path a t.toNNReal ω) l ∧
      nativeScore E a ω l t.toNNReal - mindActivity (E.observed.path a t.toNNReal ω) l ≤ Rhi l) ∧
    |CountableScopeRepair.CompleteProjection.coordinateInnovation E a
      (.inr (.inl l)) t.toNNReal ω| ≤ b
  rivals : ∀ t ∈ Icc (0 : ℝ) d, beforeFirst E a H ω t → ∀ l,
    l ≠ i → l ≠ j → nativeGuard E a ω l t.toNNReal < 0

theorem native_first_capture (a : A) (H : ℝ≥0) (i j : Fin (N a))
    (hlo : ∀ l, l = i ∨ l = j → (E.normal.range a).lower (.inr (.inl l)) = some 0)
    (hup : ∀ l, l = i ∨ l = j → (E.normal.range a).upper (.inr (.inl l)) = none) :
    ∀ᵐ ω ∂μ, ∀ z (Klo Khi Rlo Rhi : Fin (N a) → ℝ) b d,
      FirstCaptureBudget E a H ω i j z Klo Khi Rlo Rhi b d →
      ∃ t ∈ Icc (0 : ℝ) d, ((nativeClock E a H ω true).search 0).event = some (t, i) := by
  filter_upwards [native_activity_enclosure E a i H (hlo i (Or.inl rfl)) (hup i (Or.inl rfl)),
    native_activity_enclosure E a j H (hlo j (Or.inr rfl)) (hup j (Or.inr rfl)),
    native_guard_actual E] with ω hAi hAj hg z Klo Khi Rlo Rhi b d C
  have hν := (E.observed.member a).activity.ν_pos
  have hreq : requiredActivity E a (Rhi i) ≤ requiredActivity E a (Rlo i) := by
    exact max_le_max le_rfl (by linarith [C.rating_order i (Or.inl rfl)])
  have hzi : z < requiredActivity E a (Rlo i) + 4 * b := by
    linarith [C.below i (Or.inl rfl), C.noise_nonnegative]
  have hd0 : 0 < d := by rw [C.deadline]; exact reference_hit_pos hν hzi C.high_target
  have hactivity (l : Fin (N a)) (hl : l = i ∨ l = j) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) d) (hb : beforeFirst E a H ω t) :
      referenceActivity (E.observed.member a).activity.ν (Klo l) z t - 4 * b ≤
        mindActivity (E.observed.path a t.toNNReal ω) l ∧
      mindActivity (E.observed.path a t.toNNReal ω) l ≤
        referenceActivity (E.observed.member a).activity.ν (Khi l) z t + 4 * b := by
    have hA : ∀ Klo Khi b : ℝ, 0 ≤ Klo → 0 ≤ Khi → 0 ≤ b →
      ∀ t : HorizonTime (H : ℝ),
      (∀ s : HorizonTime (H : ℝ), s ≤ t →
        Klo ≤ GivenCompleteHistory.target E.observed a ⟨s, s.property.1⟩ ω l ∧
        GivenCompleteHistory.target E.observed a ⟨s, s.property.1⟩ ω l ≤ Khi) →
      (∀ s : HorizonTime (H : ℝ), s ≤ t →
        |CountableScopeRepair.CompleteProjection.coordinateInnovation E a
          (.inr (.inl l)) ⟨s, s.property.1⟩ ω| ≤ b) →
      referenceActivity (E.observed.member a).activity.ν Klo
          (mindActivity (E.observed.path a 0 ω) l) t - 4 * b ≤
        mindActivity (E.observed.path a ⟨t, t.property.1⟩ ω) l ∧
      mindActivity (E.observed.path a ⟨t, t.property.1⟩ ω) l ≤
        referenceActivity (E.observed.member a).activity.ν Khi
          (mindActivity (E.observed.path a 0 ω) l) t + 4 * b := by
      rcases hl with rfl | rfl
      · exact hAi
      · exact hAj
    have hprefix (s : HorizonTime (H : ℝ)) (hs : s ≤ (⟨t, ht.1, ht.2.trans C.horizon.le⟩ :
        HorizonTime (H : ℝ))) :=
      C.bounds s ⟨s.property.1, (show (s : ℝ) ≤ t from hs).trans ht.2⟩
        (fun u q he ↦ (show (s : ℝ) ≤ t from hs).trans (hb u q he)) l hl
    have hnn (s : HorizonTime (H : ℝ)) : (s : ℝ).toNNReal = ⟨s, s.property.1⟩ := by
      ext
      exact Real.coe_toNNReal _ s.property.1
    have hh := hA (Klo l) (Khi l) b (C.nonnegative l hl).1 (C.nonnegative l hl).2
      C.noise_nonnegative ⟨t, ht.1, ht.2.trans C.horizon.le⟩
      (by intro s hs; simpa only [hnn] using (hprefix s hs).1)
      (by intro s hs; simpa only [hnn] using (hprefix s hs).2.2)
    have htn : t.toNNReal = (⟨t, ht.1⟩ : ℝ≥0) := by ext; exact Real.coe_toNNReal _ ht.1
    simpa only [C.starts l hl, htn] using hh
  have hlow (t : ℝ) (ht : t ∈ Icc (0 : ℝ) d) (hb : beforeFirst E a H ω t) :
      nativeGuard E a ω j t.toNNReal < 0 := by
    have hx := (hactivity j (Or.inr rfl) t ht hb).2
    have hr := (C.bounds t ht hb j (Or.inr rfl)).2.1.2
    have hzj : z < requiredActivity E a (Rhi j) - 4 * b := by
      linarith [C.below j (Or.inr rfl)]
    have hbelow : referenceActivity (E.observed.member a).activity.ν (Khi j) z t <
        requiredActivity E a (Rhi j) - 4 * b := by
      rcases C.low_target with hlow | ⟨hK, htime⟩
      · exact reference_below_limit hν hzj hlow ht.1
      · exact reference_before_hit hν hzj hK (ht.2.trans_lt htime)
    rw [hg]
    have hlt : mindActivity (E.observed.path a t.toNNReal ω) j <
        requiredActivity E a (Rhi j) := by linarith
    rcases lt_max_iff.mp hlt with ha | hy
    · exact (min_le_left _ _).trans_lt (sub_neg.mpr ha)
    · exact (min_le_right _ _).trans_lt (by linarith)
  let S := nativeClock E a H ω true
  have hrel : S.release 0 = 0 := S.initial_release
  have hresult := search_selects_by_before (S.search 0) i
    (show S.release 0 ≤ d by rw [hrel]; exact hd0.le) C.horizon.le ?_ ?_
  · simpa only [hrel] using hresult
  · intro hb
    have hx := (hactivity i (Or.inl rfl) d ⟨hd0.le, le_rfl⟩ hb).1
    have hr := (C.bounds d ⟨hd0.le, le_rfl⟩ hb i (Or.inl rfl)).2.1.1
    have he := reference_hit_level hν hzi C.high_target
    rw [← C.deadline] at he
    rw [he] at hx
    rw [native_clock_guard E a H ω d ⟨hd0.le, C.horizon.le⟩, hg]
    have ha := le_max_left (E.observed.member a).reads.awarenessBar
      ((E.observed.member a).reads.attentionBar - Rlo i)
    have hy := le_max_right (E.observed.member a).reads.awarenessBar
      ((E.observed.member a).reads.attentionBar - Rlo i)
    exact le_min (le_min (by dsimp [requiredActivity] at hx; linarith)
      (by dsimp [requiredActivity] at hx; linarith))
      (by rw [C.free]; simpa using hd0.le)
  · intro t ht hb l hli
    have ht' : t ∈ Icc (0 : ℝ) d := by simpa only [hrel] using ht
    rw [native_clock_guard E a H ω t ⟨ht'.1, ht'.2.trans C.horizon.le⟩]
    by_cases hlj : l = j
    · subst l
      exact (min_le_left _ _).trans_lt (hlow t ht' hb)
    · exact (min_le_left _ _).trans_lt (C.rivals t ht' hb l hli hlj)

end
end MindFormal.CompanionAttention
