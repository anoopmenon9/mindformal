/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.WriteAndRace

/-! Component enclosures for the complete native II writer. These are the
printed B and O hypotheses, not prescribed endpoint changes or clock records. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

structure BindingEnclosure (a : A) (ω : Ω) (i j : Fin (N a)) (s t : ℝ≥0)
    (aLo pLo pHi wHi error mLo : ℝ) : Prop where
  activity_positive : 0 < aLo
  error_nonnegative : 0 ≤ error
  gain_positive : 0 < mLo
  separated : wHi < pLo
  margin_positive : 0 < bindingMargin (E.observed.member a).β aLo pLo pHi wHi error
  bounds : ∀ u ∈ Icc (s : ℝ) t,
    pLo ≤ nativePresence E a ω j u.toNNReal ∧
    nativePresence E a ω j u.toNNReal ≤ pHi ∧
    aLo ≤ mindActivity (E.observed.path a u.toNNReal ω) i ∧
    mindRelation (E.observed.path a u.toNNReal ω) i j ≤ wHi ∧
    -error ≤ nativeDrive E a ω i u.toNNReal - nativePrediction E a ω i u.toNNReal ∧
    mLo ≤ nativeGain E a ω u.toNNReal

structure OmissionEnclosure (a : A) (ω : Ω) (i j : Fin (N a)) (s t : ℝ≥0)
    (pLo pHi prediction inactive mLo : ℝ) : Prop where
  prediction_positive : 0 < prediction
  gain_positive : 0 < mLo
  margin_positive : 0 < omissionMargin (E.observed.member a).β pLo pHi prediction inactive
  bounds : ∀ u ∈ Icc (s : ℝ) t,
    pLo ≤ nativePresence E a ω j u.toNNReal ∧
    nativePresence E a ω j u.toNNReal ≤ pHi ∧
    nativeDrive E a ω i u.toNNReal = 0 ∧
    prediction ≤ nativePrediction E a ω i u.toNNReal ∧
    0 ≤ mindRelation (E.observed.path a u.toNNReal ω) i j ∧
    mindActivity (E.observed.path a u.toNNReal ω) i ≤ inactive ∧
    mLo ≤ nativeGain E a ω u.toNNReal

theorem native_binding (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (s t : ℝ≥0), s ≤ t → t ≤ H →
      ∀ aLo pLo pHi wHi error mLo b : ℝ,
      BindingEnclosure E a ω i j s t aLo pLo pHi wHi error mLo →
      |innovation E k a (.inl (i, j)) ω t - innovation E k a (.inl (i, j)) ω s| ≤ b →
      mLo * bindingMargin (E.observed.member a).β aLo pLo pHi wHi error *
          ((t : ℝ) - s) - b ≤
        mindRelation (E.observed.path a t ω) i j - mindRelation (E.observed.path a s ω) i j := by
  filter_upwards [native_relation_lower E floor, E.observed.physical]
    with ω he hp k a H hH i j s t hst ht aLo pLo pHi wHi error mLo b enc hn
  apply he k a H hH i j s t hst ht _ b ?_ hn
  intro u hu
  rcases enc.bounds u hu with ⟨hpL, hpH, hx, hW, hE, hm⟩
  rw [native_relation_writer]
  exact signed_binding_bound (E.admitted a).binding_positive.le
    (E.admitted a).binding_lt_one.le enc.activity_positive.le
    ((E.admitted a).presence_nonnegative _ ((hp a u.toNNReal).2 j))
    hpL hpH hx hW enc.separated enc.error_nonnegative hE
    enc.gain_positive.le hm enc.margin_positive

theorem native_omission (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (s t : ℝ≥0), s ≤ t → t ≤ H →
      ∀ pLo pHi prediction inactive mLo b : ℝ,
      OmissionEnclosure E a ω i j s t pLo pHi prediction inactive mLo →
      |innovation E k a (.inl (i, j)) ω t - innovation E k a (.inl (i, j)) ω s| ≤ b →
      mLo * omissionMargin (E.observed.member a).β pLo pHi prediction inactive *
          ((t : ℝ) - s) - b ≤
        mindRelation (E.observed.path a s ω) i j - mindRelation (E.observed.path a t ω) i j := by
  filter_upwards [native_relation_upper E floor, E.observed.physical]
    with ω he hp k a H hH i j s t hst ht pLo pHi prediction inactive mLo b enc hn
  have hi := he k a H hH i j s t hst ht
    (-mLo * omissionMargin (E.observed.member a).β pLo pHi prediction inactive) b ?_ hn
  · nlinarith [hi]
  intro u hu
  rcases enc.bounds u hu with ⟨hpL, hpH, hd, hS, hW, hx, hm⟩
  rw [native_relation_writer, hd, zero_sub]
  exact signed_omission_bound (E.admitted a).binding_positive.le
    (E.admitted a).binding_lt_one.le
    ((E.admitted a).presence_nonnegative _ ((hp a u.toNNReal).2 j))
    hpL hpH hS enc.prediction_positive.le ((hp a u.toNNReal).1 i) hx hW
    enc.gain_positive.le hm enc.margin_positive

theorem native_retention (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (s t : ℝ≥0), s ≤ t → t ≤ H → ∀ F b : ℝ,
      (∀ u ∈ Icc (s : ℝ) t, |writer E a ω u.toNNReal (.inl (i, j))| ≤ F) →
      |innovation E k a (.inl (i, j)) ω t - innovation E k a (.inl (i, j)) ω s| ≤ b →
      |mindRelation (E.observed.path a t ω) i j -
        mindRelation (E.observed.path a s ω) i j| ≤ F * ((t : ℝ) - s) + b := by
  filter_upwards [native_relation_lower E floor, native_relation_upper E floor]
    with ω hl hu k a H hH i j s t hst ht F b hd hn
  have hL := hl k a H hH i j s t hst ht (-F) b
    (fun u h ↦ (abs_le.mp (hd u h)).1) hn
  have hU := hu k a H hH i j s t hst ht F b
    (fun u h ↦ (abs_le.mp (hd u h)).2) hn
  exact abs_le.mpr ⟨by nlinarith, hU⟩

end
end MindFormal.CompanionAttention
