import MindFormal.Run.A775KilledProbe.Probe

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! RC1.10 and RC1.7 on G13's complete-history operators.

The cue's causal contribution: the no-cue comparison probe runs from the cue arm's own complete
preparation with the cue's external input removed, every writer and native event running again;
the contribution is the matched no-hit contrast `μ_pre (Q_∅ - Q_cue) 1`, of the same sign
(`cue_contribution`). A no-cue arm whose preparation has that law and whose probe has the same
coupling response has exactly the comparison's awareness probability (`noCue_arm`). No coupling of
the two outcomes is used.

Spacing: two histories with the same number of segments, the same complete entering law and the
same probe response change the recall probability by the telescoped sum over their complete
factors (`spacing_change`); spacing helps, does nothing or harms exactly as that sum is positive,
zero or negative. A factor served by the same coupling response in both histories is the same
kernel and contributes nothing (`factor_congr`, `spacing_term_zero`). -/

namespace MindFormal.A775KilledProbe
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
  A769RestartConsumers A764RetentionMonotone A760RecallComparison GivenCompleteHistory
open scoped NNReal ENNReal

variable {A J : Type*} [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]

section Congr
variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
  {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
  {B : J → ℝ≥0 → Ω → ℝ} {B' : J → ℝ≥0 → Ω' → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hB' : BrownianFiltration μ' ℱ' B'}
  {memb memb' : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
  {u u' : Program A N} {c c' ℓ ℓ' : ℝ≥0}

/-- Two couplings with the same response have the same segment kernel, on any grounds. -/
theorem segment_congr
    (P : WellPosed hB memb (afterRespond (n := n) (V := V) (Λ := Λ) u c)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (P' : WellPosed hB' memb' (afterRespond (n := n) (V := V) (Λ := Λ) u' c')
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ'))
    (h : P'.response = P.response) : segment P' = segment P := by
  unfold segment segmentResponse
  rw [h]

theorem success_congr
    (P : WellPosed hB memb (afterRespond (n := n) (V := V) (Λ := Λ) u c)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (P' : WellPosed hB' memb' (afterRespond (n := n) (V := V) (Λ := Λ) u' c')
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (h : P'.response = P.response) (a : A) (i : Fin (N a)) (α : ℝ) :
    success P' a i α = success P a i α := by
  unfold success killed
  rw [segment_congr P P' h]

end Congr

section Cue
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}

omit [Fintype J] in
/-- **What a test writes.** Along the actual run, on every stopped window, each link's change over
a test `[t₁, t₂]` is Equation II's complete drift integrated over the test on the same paths, plus
its own innovation's increment; links have no boundary push. -/
theorem test_write (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ (k : ℕ) (a : A) (t₁ t₂ : ℝ≥0), t₁ ≤ t₂ → t₂ ≤ (E.equations.window k).time ω →
      ∀ i j : Fin (N a),
        E.observed.path a t₂ ω (.inl (i, j)) - E.observed.path a t₁ ω (.inl (i, j)) =
          (∫ s in (t₁ : ℝ)..(t₂ : ℝ), writer E a ω s.toNNReal (.inl (i, j))) +
            (innovation E k a (.inl (i, j)) ω t₂ - innovation E k a (.inl (i, j)) ω t₁) := by
  filter_upwards [coordinate_dynamics E, E.normal.net, E.normal.lower_absent,
    E.normal.upper_absent] with ω hd hnet hlo hup k a t₁ t₂ h12 hT i j
  have hc := hd k a t₂ hT (.inl (i, j))
  have hpush : ∀ t, E.observed.push a t ω (.inl (i, j)) = 0 := fun t ↦ by
    rw [hnet a t, Pi.sub_apply, hlo a _ (floor.links a i j) t, hup a _ (floor.upper a _) t,
      sub_zero]
  have h2 := hc.2 t₂ le_rfl
  have h1 := hc.2 t₁ h12
  have hint₁ : IntervalIntegrable (fun s : ℝ ↦ writer E a ω s.toNNReal (.inl (i, j))) volume 0 t₁ :=
    hc.1.mono_set (by
      rw [uIcc_of_le t₁.coe_nonneg, uIcc_of_le t₂.coe_nonneg]
      exact Icc_subset_Icc le_rfl (by exact_mod_cast h12))
  rw [h2, h1, hpush, hpush, ← intervalIntegral.integral_interval_sub_left hc.1 hint₁]
  ring

/-- **RC1.10, the cue's causal contribution.** For an exogenous history ending at the onset, a cue
probe and a no-cue comparison probe of the same window (the latter's input the cue's removed, its
own coupling with every writer and native event running again), the cue's signed contribution
`F_H - F_∅`, with `F_∅` the comparison's awareness probability from the cue arm's own complete
preparation `μ_pre`, is the matched no-hit contrast `μ_pre (Q_∅ - Q_cue) 1`; the cue helps, has no
effect or hurts exactly as that contrast is positive, zero or negative. -/
theorem cue_contribution (floor : A674GeneralNoise.FloorOnly E) {u : Program A N}
    (hu : Exogenous E u) {m : ℕ} (H : ExogenousHistory E u m) {ℓ : ℝ≥0}
    (Pcue : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u H.last)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    {u₀ : Program A N}
    (P₀ : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u₀ H.last)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (a : A) (i : Fin (N a)) (α : ℝ) :
    μ.real (probeHit E a i H.last ℓ α) -
        ∫ z, success P₀ a i α z ∂(pushUpTo H.factor m (entering₀ E)) =
      ∫ z, ((killed P₀ a i α z).real univ - (killed Pcue a i α z).real univ)
        ∂(pushUpTo H.factor m (entering₀ E)) ∧
    (0 < μ.real (probeHit E a i H.last ℓ α) -
        ∫ z, success P₀ a i α z ∂(pushUpTo H.factor m (entering₀ E)) ↔
      0 < ∫ z, ((killed P₀ a i α z).real univ - (killed Pcue a i α z).real univ)
        ∂(pushUpTo H.factor m (entering₀ E))) ∧
    (μ.real (probeHit E a i H.last ℓ α) -
        ∫ z, success P₀ a i α z ∂(pushUpTo H.factor m (entering₀ E)) = 0 ↔
      ∫ z, ((killed P₀ a i α z).real univ - (killed Pcue a i α z).real univ)
        ∂(pushUpTo H.factor m (entering₀ E)) = 0) ∧
    (μ.real (probeHit E a i H.last ℓ α) -
        ∫ z, success P₀ a i α z ∂(pushUpTo H.factor m (entering₀ E)) < 0 ↔
      ∫ z, ((killed P₀ a i α z).real univ - (killed Pcue a i α z).real univ)
        ∂(pushUpTo H.factor m (entering₀ E)) < 0) := by
  have hid : μ.real (probeHit E a i H.last ℓ α) -
        ∫ z, success P₀ a i α z ∂(pushUpTo H.factor m (entering₀ E)) =
      ∫ z, ((killed P₀ a i α z).real univ - (killed Pcue a i α z).real univ)
        ∂(pushUpTo H.factor m (entering₀ E)) := by
    rw [(recall_product floor hu H Pcue a i α).2, ← integral_sub
      ((success_bounded Pcue a i α).integrable _) ((success_bounded P₀ a i α).integrable _)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [success]
    ring
  exact ⟨hid, by rw [hid], by rw [hid], by rw [hid]⟩

/-- **The matched no-cue arm.** Any no-cue arm (possibly on another ground) whose complete
preparation at the onset has the law `ν` and whose probe coupling has the comparison's response
recalls with probability exactly the comparison's awareness probability from `ν`. -/
theorem noCue_arm {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    [IsProbabilityMeasure μ₀] {ℱ₀ : Filtration ℝ≥0 mΩ₀} {B₀ : J → ℝ≥0 → Ω₀ → ℝ}
    {hB₀ : BrownianFiltration μ₀ ℱ₀ B₀}
    {E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₀}
    (floor₀ : A674GeneralNoise.FloorOnly E₀) {u₀' : Program A N} (hu₀ : Exogenous E₀ u₀')
    {p ℓ : ℝ≥0}
    (P₀' : WellPosed hB₀ E₀.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u₀' p)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J} {u₀ : Program A N} {c : ℝ≥0}
    (P₀ : WellPosed hB memb (afterRespond (n := n) (V := V) (Λ := Λ) u₀ c)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (hP : P₀'.response = P₀.response) {ν : Measure (Info A N n V Λ)}
    (hprep : μ₀.map (info E₀.observed p) = ν) (a : A) (i : Fin (N a)) (α : ℝ) :
    μ₀.real (probeHit E₀ a i p ℓ α) = ∫ z, success P₀ a i α z ∂ν := by
  rw [recall_at_onset floor₀ hu₀ P₀' a i α, hprep, success_congr P₀ P₀' hP]

end Cue

section Spacing
variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
  {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
  {B : J → ℝ≥0 → Ω → ℝ} {B' : J → ℝ≥0 → Ω' → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hB' : BrownianFiltration μ' ℱ' B'}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB'}
  {u u' : Program A N} {m : ℕ}

/-- A factor served by couplings with the same response in two histories is the same kernel. -/
theorem factor_congr (H : ExogenousHistory E u m) (H' : ExogenousHistory E' u' m) (b : Fin m)
    (h : (H'.coupling b).response = (H.coupling b).response) : H'.factor b = H.factor b := by
  simp only [ExogenousHistory.factor, b.isLt, dite_true, Fin.eta]
  rw [segment_congr _ _ h]

/-- The spacing term of a factor that is the same kernel in both histories is zero. -/
theorem spacing_term_zero {S : Type*} [MeasurableSpace S] (K K' : ℕ → Kernel S S)
    (ν : Measure S) (b : ℕ) (G : S → ℝ) (h : K' b = K b) :
    ∫ z, (act (K' b) G z - act (K b) G z) ∂ν = 0 := by
  simp [h]

/-- **RC1.7, spacing's exact finite-change test.** Two exogenous histories with the same number
of segments (fixed pairings; their gaps may differ), the same complete entering law and the same
probe response: the change of the recall probability is the telescoped sum, over the factors, of
the entering law carried by the changed history's earlier factors, against the change of factor
`b`, applied to the unchanged history's later factors and the probe's success function. Spacing
helps, does nothing or harms exactly as the sum is positive, zero or negative. Every factor is a
complete transition: loss of activity, continuing learning, native returns and changing gain in a
longer gap are inside it. -/
theorem spacing_change (floor : A674GeneralNoise.FloorOnly E) (hu : Exogenous E u)
    (floor' : A674GeneralNoise.FloorOnly E') (hu' : Exogenous E' u')
    (H : ExogenousHistory E u m) (H' : ExogenousHistory E' u' m) {ℓ : ℝ≥0}
    (P : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u H.last)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (P' : WellPosed hB' E'.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u' H'.last)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (hP : P'.response = P.response) (hent : entering₀ (μ := μ') E' = entering₀ (μ := μ) E)
    (a : A) (i : Fin (N a)) (α : ℝ) :
    μ'.real (probeHit E' a i H'.last ℓ α) - μ.real (probeHit E a i H.last ℓ α) =
        ∑ b ∈ Finset.range m, ∫ z,
          (act (H'.factor b) (actUpTo (fun k ↦ H.factor (b + 1 + k)) (m - (b + 1))
              (success P a i α)) z -
            act (H.factor b) (actUpTo (fun k ↦ H.factor (b + 1 + k)) (m - (b + 1))
              (success P a i α)) z) ∂(pushUpTo H'.factor b (entering₀ E)) ∧
      (μ.real (probeHit E a i H.last ℓ α) < μ'.real (probeHit E' a i H'.last ℓ α) ↔
        0 < ∑ b ∈ Finset.range m, ∫ z,
          (act (H'.factor b) (actUpTo (fun k ↦ H.factor (b + 1 + k)) (m - (b + 1))
              (success P a i α)) z -
            act (H.factor b) (actUpTo (fun k ↦ H.factor (b + 1 + k)) (m - (b + 1))
              (success P a i α)) z) ∂(pushUpTo H'.factor b (entering₀ E))) ∧
      (μ'.real (probeHit E' a i H'.last ℓ α) = μ.real (probeHit E a i H.last ℓ α) ↔
        ∑ b ∈ Finset.range m, ∫ z,
          (act (H'.factor b) (actUpTo (fun k ↦ H.factor (b + 1 + k)) (m - (b + 1))
              (success P a i α)) z -
            act (H.factor b) (actUpTo (fun k ↦ H.factor (b + 1 + k)) (m - (b + 1))
              (success P a i α)) z) ∂(pushUpTo H'.factor b (entering₀ E)) = 0) ∧
      (μ'.real (probeHit E' a i H'.last ℓ α) < μ.real (probeHit E a i H.last ℓ α) ↔
        ∑ b ∈ Finset.range m, ∫ z,
          (act (H'.factor b) (actUpTo (fun k ↦ H.factor (b + 1 + k)) (m - (b + 1))
              (success P a i α)) z -
            act (H.factor b) (actUpTo (fun k ↦ H.factor (b + 1 + k)) (m - (b + 1))
              (success P a i α)) z) ∂(pushUpTo H'.factor b (entering₀ E)) < 0) := by
  have hid : μ'.real (probeHit E' a i H'.last ℓ α) - μ.real (probeHit E a i H.last ℓ α) =
      ∑ b ∈ Finset.range m, ∫ z,
        (act (H'.factor b) (actUpTo (fun k ↦ H.factor (b + 1 + k)) (m - (b + 1))
            (success P a i α)) z -
          act (H.factor b) (actUpTo (fun k ↦ H.factor (b + 1 + k)) (m - (b + 1))
            (success P a i α)) z) ∂(pushUpTo H'.factor b (entering₀ E)) := by
    rw [(recall_product floor' hu' H' P' a i α).1, (recall_product floor hu H P a i α).1, hent,
      success_congr P P' hP]
    exact telescope H.factor H'.factor (entering₀ E) (success_bounded P a i α) m
  refine ⟨hid, ?_, ?_, ?_⟩
  · rw [← hid, sub_pos]
  · rw [← hid, sub_eq_zero]
  · rw [← hid, sub_neg]

end Spacing
end
end MindFormal.A775KilledProbe
