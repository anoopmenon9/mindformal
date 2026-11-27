/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.WriteBounds
import MindFormal.Tools.CompanionAttention.EpisodeBudget

/-! Complete signed detail replacement and simultaneous setting retention. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CompanionAttention
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- On arbitrary measurable recall episodes, integrate BOTH terms of II
for the alternative and the original detail, subtract their two original
innovations, and pay the adverse difference over every gap. Simultaneously
every setting row retains its initial excess up to its full writer and
original-noise bill. Nothing requires either detail to be IV's winner.
The model's complete clocks, world, III and D4 remain live throughout. -/
theorem native_recall_bank (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (e d c : Fin (N a)) (S : Set ℝ), MeasurableSet S →
      ∀ aLo pLo pHi wHi error prediction inactive mLo gaps be bd : ℝ,
      (∀ u ∈ Icc (0 : ℝ) H, u ∈ S →
        BindingEnclosure E a ω e c u.toNNReal u.toNNReal aLo pLo pHi wHi error mLo) →
      (∀ u ∈ Icc (0 : ℝ) H, u ∈ S →
        OmissionEnclosure E a ω d c u.toNNReal u.toNNReal pLo pHi prediction inactive mLo) →
      -gaps ≤ (∫ u in (0 : ℝ)..H, Sᶜ.indicator (fun v ↦
        writer E a ω v.toNNReal (.inl (e, c)) - writer E a ω v.toNNReal (.inl (d, c))) u) →
      |innovation E k a (.inl (e, c)) ω H - innovation E k a (.inl (e, c)) ω 0| ≤ be →
      |innovation E k a (.inl (d, c)) ω H - innovation E k a (.inl (d, c)) ω 0| ≤ bd →
      let bill := mLo *
        (bindingMargin (E.observed.member a).β aLo pLo pHi wHi error +
          omissionMargin (E.observed.member a).β pLo pHi prediction inactive) *
        (∫ u in (0 : ℝ)..H, S.indicator (fun _ ↦ (1 : ℝ)) u) - be - bd - gaps
      (mindRelation (E.observed.path a 0 ω) e c - mindRelation (E.observed.path a 0 ω) d c +
          bill ≤ mindRelation (E.observed.path a H ω) e c -
            mindRelation (E.observed.path a H ω) d c) ∧
      (∀ (i j : Fin (N a)) (F b threshold : ℝ),
        (∀ u ∈ Icc (0 : ℝ) H, |writer E a ω u.toNNReal (.inl (i, j))| ≤ F) →
        |innovation E k a (.inl (i, j)) ω H - innovation E k a (.inl (i, j)) ω 0| ≤ b →
        threshold + F * H + b ≤ mindRelation (E.observed.path a 0 ω) i j →
        threshold ≤ mindRelation (E.observed.path a H ω) i j) := by
  filter_upwards [native_relation_interval E floor, native_retention E floor,
    E.observed.physical] with ω he hr hp k a H hH e d c S hS
      aLo pLo pHi wHi error prediction inactive mLo gaps be bd hbe hbd hout hne hnd
  dsimp only
  obtain ⟨hie, hwe⟩ := he k a H hH e c 0 H H.coe_nonneg le_rfl
  obtain ⟨hid, hwd⟩ := he k a H hH d c 0 H H.coe_nonneg le_rfl
  simp only [NNReal.coe_zero] at hie hid hwe hwd
  have hb := episode_integral_lower
    (δ := mLo * (bindingMargin (E.observed.member a).β aLo pLo pHi wHi error +
      omissionMargin (E.observed.member a).β pLo pHi prediction inactive))
    H.coe_nonneg hS (hie.sub hid) ?_ hout
  · rw [intervalIntegral.integral_sub hie hid] at hb
    refine ⟨?_, ?_⟩
    · linarith [(abs_le.mp hne).1, (abs_le.mp hnd).2]
    · intro i j F b threshold hd hn hstart
      have ht := hr k a H hH i j 0 H H.coe_nonneg le_rfl F b hd hn
      simp only [NNReal.coe_zero, sub_zero] at ht
      linarith [(abs_le.mp ht).1]
  intro u hu hs
  have en := hbe u hu hs
  have dn := hbd u hu hs
  have htime : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
  have hu' : u ∈ Icc ((u.toNNReal : ℝ≥0) : ℝ) u.toNNReal := by
    simp only [htime, mem_Icc, le_refl, and_self]
  rcases en.bounds u hu' with ⟨hpL, hpH, hx, hW, hE, hm⟩
  have he' := signed_binding_bound (E.admitted a).binding_positive.le
    (E.admitted a).binding_lt_one.le en.activity_positive.le
    ((E.admitted a).presence_nonnegative _ ((hp a u.toNNReal).2 c))
    hpL hpH hx hW en.separated en.error_nonnegative hE
    en.gain_positive.le hm en.margin_positive
  rcases dn.bounds u hu' with ⟨hdL, hdH, hdrive, hpred, hrel, hact, hgain⟩
  have hd' := signed_omission_bound (E.admitted a).binding_positive.le
    (E.admitted a).binding_lt_one.le
    ((E.admitted a).presence_nonnegative _ ((hp a u.toNNReal).2 c))
    hdL hdH hpred dn.prediction_positive.le ((hp a u.toNNReal).1 d) hact hrel
    dn.gain_positive.le hgain dn.margin_positive
  rw [native_relation_writer, native_relation_writer, hdrive, zero_sub]
  dsimp only [nativePresence] at *
  nlinarith

end
end MindFormal.CompanionSearch
