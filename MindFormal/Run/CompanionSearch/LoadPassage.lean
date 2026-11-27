/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionSearch.PassageCertificate
import MindFormal.Tools.CompanionSearch.LoadPassage

/-! Fixed-support passage prices on complete native experiments. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Two complete native conditions with matched entry, rate and loading
norm have exactly the R7 extra waiting price when their full targets are
held until first awareness. The constructed same-driver comparisons use
the first condition's actual normalized original innovation and order the
whole crossing events as well as means. No event-conditioned Brownian law
or frozen relation bank is substituted for either complete experiment. -/
theorem native_load_waiting_price (a : A) (i : Fin (N a))
    {χ x α z P g D₁ D₂ : ℝ} (hχ : 0 < χ) (hx : 0 ≤ x) (ha : x < α)
    (hz : 0 ≤ z) (hP : 0 < P) (hg : 0 ≤ g) (hD : 0 ≤ D₁) (hDD : D₁ ≤ D₂)
    (hrate : (F.observed.member a).activity.ν = (E.observed.member a).activity.ν)
    (hnE : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hnF : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((F.observed.member a).amplitude
      (F.observed.path a t ω, F.observed.input t ω a, F.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hloE : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hupE : (E.normal.range a).upper (.inr (.inl i)) = none)
    (hloF : (F.normal.range a).lower (.inr (.inl i)) = some 0)
    (hupF : (F.normal.range a).upper (.inr (.inl i)) = none)
    (h0E : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = x)
    (h0F : ∀ᵐ ω ∂μ, activity F.observed a 0 ω i = x)
    (hTE : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
      levelHit (fun s ω ↦ activity E.observed a s ω i) α ω →
      target E.observed a t ω i = loadTarget z P g D₁)
    (hTF : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
      levelHit (fun s ω ↦ activity F.observed a s ω i) α ω →
      target F.observed a t ω i = loadTarget z P g D₂) :
    let ν := (E.observed.member a).activity.ν
    let τE : Ω → ℝ≥0∞ := levelHit (fun t ω ↦ activity E.observed a t ω i) α
    let τF : Ω → ℝ≥0∞ := levelHit (fun t ω ↦ activity F.observed a t ω i) α
    ((∫ ω, (τF ω).toReal ∂μ) - (∫ ω, (τE ω).toReal ∂μ) =
      ouMeanPotential ν χ (loadTarget z P g D₂) α x -
        ouMeanPotential ν χ (loadTarget z P g D₁) α x) ∧
    0 ≤ (∫ ω, (τF ω).toReal ∂μ) - (∫ ω, (τE ω).toReal ∂μ) ∧
    (0 < (∫ ω, (τF ω).toReal ∂μ) - (∫ ω, (τE ω).toReal ∂μ) ↔
      D₁ < D₂ ∧ 0 < loadTarget z P g D₁) ∧
    (∃ (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ)
      (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t ↦ W t ω),
      (∀ ω, W 0 ω = 0) ∧
      (∀ᵐ ω ∂μ, ∀ H : ℝ≥0,
        ScalarDynamics H.coe_nonneg
          (restrictScalar H (fun t ↦ activity E.observed a t ω i)
            (activity_continuous E.observed a ω i))
          (restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))
          (fun t ↦ ν *
            (target E.observed a t.toNNReal ω i - activity E.observed a t.toNNReal ω i))) ∧
      ∀ H : ℝ≥0, 0 < H → FixedSupportOrder
        (BrownianFiltration.singleton_natural hW hm)
        ⟨ν, (E.observed.member a).activity.ν_pos.le⟩
        χ H x α z P g D₁ D₂) := by
  dsimp only
  have hE := (native_constant_target_mean E a i hχ hnE hloE hupE
    (loadTarget z P g D₁) α x hx ha.le h0E hTE).2
  have hF := (native_constant_target_mean F a i hχ hnF hloF hupF
    (loadTarget z P g D₂) α x hx ha.le h0F hTF).2
  rw [hrate] at hF
  obtain ⟨W, hW, hm, hc, hzero, hd⟩ :=
    exists_native_norm_activity E a i hχ hnE hloE hupE
  have ho := fixed_support_order (BrownianFiltration.singleton_natural hW hm)
    (ν := ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩)
    (E.observed.member a).activity.ν_pos hχ (H := 1) (by norm_num)
    hx ha hz hP hg hD hDD
  refine ⟨?_, ?_, ?_, W, hW, hm, hc, hzero, hd, ?_⟩
  · rw [hE, hF]
  · rw [hE, hF]
    exact ho.2.2.2.2.2.2.2.2.1
  · rw [hE, hF]
    exact ho.2.2.2.2.2.2.2.2.2
  · intro H hH
    exact fixed_support_order (BrownianFiltration.singleton_natural hW hm)
      (E.observed.member a).activity.ν_pos hχ hH hx ha hz hP hg hD hDD

/-- If the held complete native target is the fixed-support clipped
target and load is beyond its algebraic clipping threshold, it is zero
until the hit. Its actual mean and inverse mean are exactly the finite,
strictly positive zero-target scale, and all additional load leaves the
comparison's full first-hit law unchanged. Both native writers remain live. -/
theorem native_load_floor (a : A) (i : Fin (N a)) {χ x α z P g D : ℝ}
    (hχ : 0 < χ) (hx : 0 ≤ x) (ha : x < α)
    (hP : 0 < P) (hg : 0 < g) (hD : 0 ≤ D) (hfloor : z / g - P ≤ D)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (h0 : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = x)
    (hT : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
      levelHit (fun s ω ↦ activity E.observed a s ω i) α ω →
      target E.observed a t ω i = loadTarget z P g D) :
    let ν := (E.observed.member a).activity.ν
    let τ : Ω → ℝ≥0∞ := levelHit (fun t ω ↦ activity E.observed a t ω i) α
    NativeMeanScale E a i χ α x ∧ loadTarget z P g D = 0 ∧
    (∫ ω, (τ ω).toReal ∂μ) = ouMeanPotential ν χ 0 α x ∧
    0 < (∫ ω, (τ ω).toReal ∂μ)⁻¹ ∧
    (∀ D' : ℝ, D ≤ D' → loadTarget z P g D' = 0 ∧
      ouMeanPotential ν χ (loadTarget z P g D') α x = ouMeanPotential ν χ 0 α x) ∧
    (z = 0 → ∀ D' : ℝ, 0 ≤ D' → loadTarget z P g D' = 0) := by
  dsimp only
  have he := load_target_zero hP hg hD hfloor
  have hT0 := hT.mono fun _ ht t htime ↦ (ht t htime).trans he
  have hm := (native_constant_target_mean E a i hχ hn hlo hup 0 α x hx ha.le h0 hT0).2
  have hpos := passage_mean_positive (ν := (E.observed.member a).activity.ν)
    (T := (0 : ℝ)) hχ.ne' hx ha
  refine ⟨native_passage_scale E a i hχ hn hlo hup α x hx ha h0,
    he, hm, ?_, ?_, ?_⟩
  · rw [hm]
    exact inv_pos.mpr hpos
  · intro D' hD'
    have he' := load_target_zero hP hg (hD.trans hD') (hfloor.trans hD')
    exact ⟨he', by rw [he']⟩
  · intro hz D' hD'
    unfold loadTarget
    simp only [hz, zero_div, zero_sub]
    exact max_eq_right (by linarith)

end
end MindFormal.CompanionSearch
