import MindFormal.Run.A909EvocationLaws.ChoicePrice
set_option linter.style.header false
set_option linter.style.longLine false

/-! The pathwise corridor over the window of the `k`-th choice: below the
innovation budgets, before the box exit, the actual run stays within the
corridor of the reference, and therefore never reaches the box. -/

namespace MindFormal.A909EvocationLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration Filter
open CountableContinuationRepair A897NativeProbability A881NativeLaw CountableScopeRepair
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {a : A}
  {answer : Ω → ℕ → Fin (N a)} {k : ℕ}

omit mΩ in
theorem stopped_le {f : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0} {ω : Ω} {u : ℝ≥0}
    (h : (u : WithTop ℝ≥0) ≤ σ ω) : stoppedProcess f σ u ω = f u ω := by
  unfold stoppedProcess
  rw [min_eq_left h]
  rfl

/-- The native representation of the run on one finite horizon. -/
def NativeRep (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (H : ℝ≥0) (ω : Ω) : Prop :=
  ∃ (hf : IntervalIntegrable (nativeWriter E a ω) volume 0 H)
    (w : C(HorizonTime H, Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ))
    (p : NormalPath H.coe_nonneg (E.normal.range a).lower (E.normal.range a).upper
      (onHorizon (H := H) (nativePath E a ω))),
    (∀ t c, w t c = CompleteProjection.coordinateInnovation E a c ⟨t, t.property.1⟩ ω) ∧
    (∀ t, onHorizon (H := H) (nativePath E a ω) t =
      forcingInput H.coe_nonneg (nativeWriter E a ω) hf (E.observed.path a 0 ω) w t + p.correction t)

omit [Fintype J] in
theorem nativeRep_ae (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) : ∀ᵐ ω ∂μ, ∀ H : ℕ, NativeRep E a (H : ℝ≥0) ω :=
  ae_all_iff.mpr fun H ↦ native_representation E a (H : ℝ≥0)

/-- Below every innovation budget, the actual run stays in the corridor of
the reference throughout the window, and inside the state box. -/
theorem ChoiceCertificate.tube (Z : ChoiceCertificate E a answer k) {ω : Ω}
    (he : ω ∈ Z.enclosure) (hact : trialStart E.observed a k ω < ⊤)
    (hquiet : ∀ c, ω ∉ excursion Z c) (Hn : ℕ)
    (hHn : (startAt E a k ω : ℝ) + Z.h ≤ Hn) (hrep : NativeRep E a (Hn : ℝ≥0) ω) :
    ∀ s : HorizonTime Z.h, ‖E.observed.path a (startAt E a k ω + ⟨s, s.property.1⟩) ω -
      Z.path ω ⟨s, s.property.1⟩‖ ≤ Z.error := by
  obtain ⟨hf, w, p, hw, hx⟩ := hrep
  set τ₀ := startAt E a k ω with hτ₀
  have hτ : (0 : ℝ) ≤ τ₀ := τ₀.coe_nonneg
  have hh : (0 : ℝ) ≤ Z.h := Z.h.coe_nonneg
  have hτh : (τ₀ : ℝ) + Z.h ≤ ((Hn : ℝ≥0) : ℝ) := by simpa only [NNReal.coe_natCast] using hHn
  have h0 : trialStart E.observed a k ω = (τ₀ : WithTop ℝ≥0) := trialStart_eq E a hact
  set σ := boxExit E a k Z.ρ ω with hσ
  have hρ : (0 : ℝ) < Z.ρ := by
    have hb := Z.box ω he ⟨0, le_rfl, hh⟩
    have herr : 0 ≤ corridorError Z.h Z.d0 ‖Z.budget‖ Z.L Z.Δ := by
      unfold corridorError
      have := Z.d0_nonneg; have := Z.Δ_nonneg
      positivity
    linarith [norm_nonneg (Z.path ω ⟨0, le_rfl⟩ - Z.path ω 0), Z.d0_nonneg]
  let x := onHorizon (H := (Hn : ℝ≥0)) (nativePath E a ω)
  let x' := windowPath hτ hτh x
  let f' : ℝ → Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ :=
    fun u ↦ nativeWriter E a ω (τ₀ + u)
  have hx' := window_forcing p hf (E.observed.path a 0 ω) hx hh hτ hτh
  let y := onHorizon (H := Z.h) (Z.path ω)
  let g := referenceWriter a (E.observed.member a).drift (Z.path ω) (Z.input ω) (Z.mode ω)
  have hy : ∀ s, y s = forcingInput hh g (Z.integrable ω) (Z.path ω 0) 0 s +
      (Z.normal ω).correction s := by
    intro s
    rw [show (forcingInput hh g (Z.integrable ω) (Z.path ω 0) 0) s =
      Z.path ω 0 + (∫ u in (0 : ℝ)..(s : ℝ), g u) + 0 from rfl, add_zero]
    exact Z.equation ω s
  -- the window start is the carried state
  have hxs : x (windowStart hτ (by linarith)) = E.observed.path a τ₀ ω := rfl
  have hpt (s : HorizonTime (Z.h : ℝ)) : x' s = E.observed.path a (τ₀ + ⟨s, s.property.1⟩) ω := by
    change E.observed.path a ⟨τ₀ + s, _⟩ ω = _
    congr 1
  have hyt (s : HorizonTime (Z.h : ℝ)) : y s = Z.path ω ⟨s, s.property.1⟩ := rfl
  -- before the box exit the innovation increments are below their budgets
  have hdrv (s : HorizonTime (Z.h : ℝ))
      (hs : ((τ₀ + ⟨s, s.property.1⟩ : ℝ≥0) : WithTop ℝ≥0) ≤ σ) :
      ‖windowIncrement hh hτ hτh w s - (0 : C(HorizonTime (Z.h : ℝ),
        Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ)) s‖ ≤ ‖Z.budget‖ := by
    rw [ContinuousMap.zero_apply, sub_zero]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg Z.budget)).mpr
    intro c
    have hn : ¬ Z.budget c ≤ |windowInnovation Z c (τ₀ + ⟨s, s.property.1⟩) ω| :=
      fun hx ↦ hquiet c ⟨_, hx⟩
    have hτσ : (τ₀ : WithTop ℝ≥0) ≤ σ :=
      (WithTop.coe_le_coe.mpr le_self_add).trans hs
    unfold windowInnovation at hn
    rw [stopped_at_add h0, stopped_at_coe h0,
      min_eq_left (add_le_add (le_refl τ₀) (show (⟨s, s.property.1⟩ : ℝ≥0) ≤ Z.h from s.property.2)),
      min_eq_right (le_self_add : τ₀ ≤ τ₀ + ⟨s, s.property.1⟩),
      stopped_le hs, stopped_le hτσ, coordinate_innovation, coordinate_innovation] at hn
    have hwc : windowIncrement hh hτ hτh w s c =
        CompleteProjection.coordinateInnovation E a c (τ₀ + ⟨s, s.property.1⟩) ω -
          CompleteProjection.coordinateInnovation E a c τ₀ ω := by
      change w _ c - w _ c = _
      rw [hw, hw]
      rfl
    rw [hwc, Real.norm_eq_abs]
    exact (lt_of_not_ge hn).le.trans ((le_abs_self (Z.budget c)).trans
      (norm_le_pi_norm Z.budget c))
  -- before the box exit the state is in the box
  have hboxed (s : HorizonTime (Z.h : ℝ))
      (hs : ((τ₀ + ⟨s, s.property.1⟩ : ℝ≥0) : WithTop ℝ≥0) ≤ σ) :
      ‖E.observed.path a (τ₀ + ⟨s, s.property.1⟩) ω - E.observed.path a τ₀ ω‖ ≤ Z.ρ := by
    by_cases hz : τ₀ + ⟨s, s.property.1⟩ = 0
    · have hτz : τ₀ = 0 := le_antisymm (hz ▸ le_self_add) zero_le
      rw [hz, hτz, sub_self, norm_zero]
      exact Z.ρ.coe_nonneg
    · have hb := norm_le_of_le_exitTime (carriedIncrement_continuous E a k ω)
        (pos_iff_ne_zero.mpr hz) hs
      rw [carriedIncrement_after E a hact (le_self_add : startAt E a k ω ≤
        startAt E a k ω + ⟨s, s.property.1⟩)] at hb
      exact hb
  have hprefix (T : HorizonTime (Z.h : ℝ))
      (hT : ((τ₀ + ⟨T, T.property.1⟩ : ℝ≥0) : WithTop ℝ≥0) ≤ σ) :
      ‖x' T - y T‖ ≤ Z.error := by
    have hle (s : HorizonTime (Z.h : ℝ)) (hsT : s ≤ T) :
        ((τ₀ + ⟨s, s.property.1⟩ : ℝ≥0) : WithTop ℝ≥0) ≤ σ :=
      (WithTop.coe_le_coe.mpr (add_le_add (le_refl τ₀) (show (⟨s, s.property.1⟩ : ℝ≥0) ≤
        ⟨T, T.property.1⟩ from hsT))).trans hT
    have hh' := normal_corridor_prefix hh (E.normal.range a).lower (E.normal.range a).upper
      f' g (window_integrable hf hτ hh hτh) (Z.integrable ω)
      (x (windowStart hτ (by linarith))) (Z.path ω 0) (windowIncrement hh hτ hτh w) 0 x' y
      (windowNormal p hh hτ hτh) (Z.normal ω) hx' hy Z.d0_nonneg (norm_nonneg Z.budget)
      Z.L_nonneg Z.Δ_nonneg (by rw [hxs]; exact Z.start ω he) T
      (fun s hs ↦ hdrv s (hle s hs)) (Z.forcing ω) (Z.forcing_integrable ω he)
      (Z.forcing_budget ω he) (fun s hs ↦ by
        have hw' := Z.writer ω he s (hboxed s (hle s hs))
        rw [hpt s, hyt s]
        exact hw') T le_rfl
    refine hh'.trans ?_
    unfold ChoiceCertificate.error corridorError
    have := Z.d0_nonneg; have := Z.Δ_nonneg; have := Z.L_nonneg
    gcongr
    exact T.property.2
  -- the box is never reached within the window
  have hnoexit : ((τ₀ + Z.h : ℝ≥0) : WithTop ℝ≥0) < σ := by
    by_contra hcon
    have hle : σ ≤ ((τ₀ + Z.h : ℝ≥0) : WithTop ℝ≥0) := le_of_not_gt hcon
    cases hσv : σ with
    | top => rw [hσv] at hle; exact absurd hle (not_le.mpr (WithTop.coe_lt_top _))
    | coe u =>
      have hu : u ≤ τ₀ + Z.h := by rw [hσv] at hle; exact_mod_cast hle
      obtain ⟨v, hvu, hv⟩ := (exitTime_le_iff (carriedIncrement_continuous E a k ω) u).mp
        (by change σ ≤ _; rw [hσv])
      have hvτ : τ₀ < v := by
        by_contra hn
        rw [carriedIncrement_before E a hact (le_of_not_gt hn), norm_zero] at hv
        exact absurd hv (not_le.mpr hρ)
      have hvh : (v : ℝ) - τ₀ ≤ Z.h := by
        have : (v : ℝ) ≤ τ₀ + Z.h := by exact_mod_cast hvu.trans hu
        linarith
      have hTpos : (0 : ℝ) ≤ (v : ℝ) - τ₀ := by
        have : (τ₀ : ℝ) < v := by exact_mod_cast hvτ
        linarith
      obtain ⟨T, hT⟩ : ∃ T : HorizonTime (Z.h : ℝ), (T : ℝ) = (v : ℝ) - τ₀ :=
        ⟨⟨(v : ℝ) - τ₀, hTpos, hvh⟩, rfl⟩
      have hTv : (τ₀ + ⟨T, T.property.1⟩ : ℝ≥0) = v := by
        ext; change (τ₀ : ℝ) + (T : ℝ) = v; rw [hT]; ring
      have hTσ : ((τ₀ + ⟨T, T.property.1⟩ : ℝ≥0) : WithTop ℝ≥0) ≤ σ := by
        rw [hTv, hσv]; exact_mod_cast hvu
      have hc := hprefix T hTσ
      rw [hpt T, hyt T, hTv] at hc
      rw [carriedIncrement_after E a hact hvτ.le] at hv
      have hbx := Z.box ω he T
      have hst := Z.start ω he
      have htri : ‖E.observed.path a v ω - E.observed.path a τ₀ ω‖ ≤
          ‖E.observed.path a v ω - Z.path ω ⟨T, T.property.1⟩‖ +
            ‖Z.path ω ⟨T, T.property.1⟩ - Z.path ω 0‖ +
            ‖E.observed.path a τ₀ ω - Z.path ω 0‖ := by
        have := norm_sub_le (E.observed.path a v ω - Z.path ω ⟨T, T.property.1⟩ +
          (Z.path ω ⟨T, T.property.1⟩ - Z.path ω 0)) (E.observed.path a τ₀ ω - Z.path ω 0)
        have h2 := norm_add_le (E.observed.path a v ω - Z.path ω ⟨T, T.property.1⟩)
          (Z.path ω ⟨T, T.property.1⟩ - Z.path ω 0)
        calc _ = ‖E.observed.path a v ω - Z.path ω ⟨T, T.property.1⟩ +
              (Z.path ω ⟨T, T.property.1⟩ - Z.path ω 0) -
              (E.observed.path a τ₀ ω - Z.path ω 0)‖ := by congr 1; abel
          _ ≤ _ := this
          _ ≤ _ := by linarith
      unfold ChoiceCertificate.error at hc
      linarith
  intro s
  have hs : ((τ₀ + ⟨s, s.property.1⟩ : ℝ≥0) : WithTop ℝ≥0) ≤ σ :=
    (WithTop.coe_le_coe.mpr (add_le_add (le_refl τ₀)
      (show (⟨s, s.property.1⟩ : ℝ≥0) ≤ Z.h from s.property.2))).trans hnoexit.le
  have := hprefix s hs
  rwa [hpt s, hyt s] at this

end
end MindFormal.A909EvocationLaws
