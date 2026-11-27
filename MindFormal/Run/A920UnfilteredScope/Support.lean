import MindFormal.Run.A920UnfilteredScope.Revealed
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false

/-! Native output support at the printed Scope. On the primitive filtration the
printed independence gives the filtered one: the value increments after a time
are independent of the information then, the world's randomness and the
activity drivers, because that information is the start, the world's randomness
as revealed and the sources up to then. The corrected-Scope support theorem
applies to the run there, and the run is the experiment. -/

namespace MindFormal.A920UnfilteredScope
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld
open A914PrimitiveLaw (ofCompl measurable_ofCompl lift)
open A907OutputSupport (worldEnv activityDrivers incrementsAfter wordCell)
open scoped NNReal ENNReal

/-- Independence carries to the completed law. -/
theorem indep_completion {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} (h : Indep m₁ m₂ μ) :
    Indep (MeasurableSpace.comap (ofCompl μ) m₁) (MeasurableSpace.comap (ofCompl μ) m₂)
      μ.completion := by
  rw [Indep_iff]
  rintro _ _ ⟨s1, hs1, rfl⟩ ⟨s2, hs2, rfl⟩
  rw [← preimage_inter]
  exact (Indep_iff _ _ μ).mp h s1 s2 hs1 hs2

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {a : A}
  (S : PrintedScope E a)

/-- The value-driver paths. -/
@[reducible] def valuePaths : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (p : S.Jv × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance

/-- The value-driver paths up to `u`. -/
@[reducible] def valuePast (u : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ (j : S.Jv) (r : ℝ≥0) (_ : r ≤ u), MeasurableSpace.comap (B j r) inferInstance

/-- The start, the world's randomness, the activity drivers and every other source. -/
@[reducible] def otherSigma : MeasurableSpace Ω :=
  MeasurableSpace.comap (A759CompleteRestart.entering E.observed) inferInstance ⊔
    @MeasurableSpace.comap _ _ S.ζ S.measZ ⊔
    MeasurableSpace.comap (fun ω (p : activityDrivers S.σx × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance ⊔
    MeasurableSpace.comap (fun ω (p : {j // j ∉ S.Jv} × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance

theorem otherSigma_le : otherSigma S ≤ mΩ := by
  let _ := S.measZ
  have hBm : ∀ j t, Measurable (B j t) := fun j t ↦
    (hB.adapted j t).measurable.mono (ℱ.le t) le_rfl
  refine sup_le (sup_le (sup_le ?_ S.ζ_measurable.comap_le) ?_) ?_
  · exact ((A759CompleteRestart.entering_measurable E.observed).mono (ℱ.le 0) le_rfl).comap_le
  · exact (Measurable.of_eval fun p : activityDrivers S.σx × ℝ≥0 ↦ hBm p.1 p.2).comap_le
  · exact (Measurable.of_eval fun p : {j // j ∉ S.Jv} × ℝ≥0 ↦ hBm p.1 p.2).comap_le

/-- On the original samples the value increments after `u` are independent of the value
paths up to `u` with everything else. -/
theorem value_increments_indep (u : ℝ≥0) :
    Indep (valuePast S u ⊔ otherSigma S) (incrSigma (fun j : S.Jv ↦ B j) u) μ := by
  have hBm : ∀ j t, Measurable (B j t) := fun j t ↦
    (hB.adapted j t).measurable.mono (ℱ.le t) le_rfl
  have hpaths : Measurable[valuePaths S] (fun ω (p : S.Jv × ℝ≥0) ↦ B p.1 p.2 ω) :=
    Measurable.of_comap_le le_rfl
  have hincr_le : incrSigma (fun j : S.Jv ↦ B j) u ≤ mΩ :=
    (Measurable.of_eval fun p : S.Jv × ℝ≥0 ↦ (hBm p.1 _).sub (hBm p.1 _)).comap_le
  have hpast_le : valuePast S u ≤ mΩ := iSup_le fun j ↦ iSup₂_le fun r _ ↦ (hBm j r).comap_le
  have h12 : Indep (incrSigma (fun j : S.Jv ↦ B j) u) (valuePast S u) μ := by
    have h := (hB.future_independent u).symm
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) ?_
    · have hR : Measurable (fun (f : J × ℝ≥0 → ℝ) (p : S.Jv × ℝ≥0) ↦ f ((p.1 : J), p.2)) :=
        Measurable.of_eval fun p ↦ measurable_pi_apply _
      change MeasurableSpace.comap ((fun (f : J × ℝ≥0 → ℝ) (p : S.Jv × ℝ≥0) ↦ f ((p.1 : J), p.2)) ∘
        fun z (p : J × ℝ≥0) ↦ B p.1 (u + p.2) z - B p.1 u z) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hR.comap_le
    · exact iSup_le fun j ↦ iSup₂_le fun r hr ↦
        ((hB.adapted j r).measurable.mono (ℱ.mono hr) le_rfl).comap_le
  have h123 : Indep (incrSigma (fun j : S.Jv ↦ B j) u ⊔ valuePast S u) (otherSigma S) μ := by
    refine indep_of_indep_of_le_left S.independent (sup_le ?_ ?_)
    · have hD : Measurable (fun (f : S.Jv × ℝ≥0 → ℝ) (p : S.Jv × ℝ≥0) ↦
          f (p.1, u + p.2) - f (p.1, u)) :=
        Measurable.of_eval fun p ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
      change MeasurableSpace.comap ((fun (f : S.Jv × ℝ≥0 → ℝ) (p : S.Jv × ℝ≥0) ↦
        f (p.1, u + p.2) - f (p.1, u)) ∘ fun ω (p : S.Jv × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hD.comap_le
    · refine iSup_le fun j ↦ iSup₂_le fun r _ ↦ ?_
      change MeasurableSpace.comap ((fun (f : S.Jv × ℝ≥0 → ℝ) ↦ f (j, r)) ∘
        fun ω (p : S.Jv × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply (j, r)).comap_le
  exact (indep_sup_of_indep hincr_le hpast_le (otherSigma_le S) h12 h123).symm

set_option maxHeartbeats 1600000 in
-- the σ-field comparisons unfold the primitive filtration
/-- **The printed independence gives the filtered one on the primitive filtration.** -/
theorem revealed_joint (s : ℝ≥0) :
    Indep (revealed E S.reveal s ⊔ (@worldEnv _ _ _ S.measZ (fun ω : NullMeasurableSpace Ω μ ↦
        S.ζ (ofCompl μ ω)) (fun j t ω ↦ B j t (ofCompl μ ω)) _ S.σx))
      (incrementsAfter (fun j : S.Jv ↦ fun t (ω : NullMeasurableSpace Ω μ) ↦ B j t (ofCompl μ ω)) s)
      μ.completion := by
  let _ := S.measZ
  have hBm : ∀ j t, Measurable (B j t) := fun j t ↦
    (hB.adapted j t).measurable.mono (ℱ.le t) le_rfl
  -- the information at `u` lies inside the value past and everything else
  have hW : (@worldEnv _ _ _ S.measZ (fun ω : NullMeasurableSpace Ω μ ↦ S.ζ (ofCompl μ ω))
      (fun j t ω ↦ B j t (ofCompl μ ω)) _ S.σx) ≤
      MeasurableSpace.comap (ofCompl μ) (otherSigma S) := by
    refine sup_le ?_ ?_
    · change MeasurableSpace.comap (S.ζ ∘ ofCompl μ) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (le_sup_right.trans (le_sup_left.trans le_sup_left))
    · change MeasurableSpace.comap ((fun ω (p : activityDrivers S.σx × ℝ≥0) ↦ B p.1 p.2 ω) ∘
        ofCompl μ) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (le_sup_right.trans le_sup_left)
  have hD : ∀ u, revealedRaw E S.reveal u ⊔ (@worldEnv _ _ _ S.measZ
      (fun ω : NullMeasurableSpace Ω μ ↦ S.ζ (ofCompl μ ω)) (fun j t ω ↦ B j t (ofCompl μ ω)) _ S.σx) ≤
      MeasurableSpace.comap (ofCompl μ) (valuePast S u ⊔ otherSigma S) := by
    intro u
    rw [MeasurableSpace.comap_sup]
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) (hW.trans le_sup_right)
    · change MeasurableSpace.comap (A759CompleteRestart.entering E.observed ∘ ofCompl μ)
        inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact (MeasurableSpace.comap_mono (le_sup_left.trans (le_sup_left.trans le_sup_left))).trans
        le_sup_right
    · exact (MeasurableSpace.comap_mono ((S.reveal_world u).trans
        (le_sup_right.trans (le_sup_left.trans le_sup_left)))).trans le_sup_right
    · refine iSup_le fun j ↦ iSup₂_le fun r hr ↦ ?_
      change MeasurableSpace.comap (B j r ∘ ofCompl μ) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      by_cases hj : j ∈ S.Jv
      · refine (MeasurableSpace.comap_mono ?_).trans le_sup_left
        exact le_iSup_of_le ⟨j, hj⟩ (le_iSup_of_le r (le_iSup_of_le hr le_rfl))
      · refine (MeasurableSpace.comap_mono ?_).trans le_sup_right
        refine le_trans ?_ le_sup_right
        change MeasurableSpace.comap ((fun (f : {j // j ∉ S.Jv} × ℝ≥0 → ℝ) ↦ f (⟨j, hj⟩, r)) ∘
          fun ω (p : {j // j ∉ S.Jv} × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  -- independence at every later time, on the completed samples
  have hind : ∀ u, Indep (revealedRaw E S.reveal u ⊔ (@worldEnv _ _ _ S.measZ
      (fun ω : NullMeasurableSpace Ω μ ↦ S.ζ (ofCompl μ ω)) (fun j t ω ↦ B j t (ofCompl μ ω)) _ S.σx))
      (incrSigma (fun (j : S.Jv) t (ω : NullMeasurableSpace Ω μ) ↦ B j t (ofCompl μ ω)) u)
      μ.completion := by
    intro u
    have h := indep_completion (μ := μ) (value_increments_indep S u)
    have he : MeasurableSpace.comap (ofCompl μ) (incrSigma (fun j : S.Jv ↦ B j) u) =
        incrSigma (fun (j : S.Jv) t (ω : NullMeasurableSpace Ω μ) ↦ B j t (ofCompl μ ω)) u :=
      MeasurableSpace.comap_comp
    rw [he] at h
    exact indep_of_indep_of_le_left h (hD u)
  have hcont : ∀ᵐ ω ∂μ.completion, ∀ j : S.Jv, Continuous fun t ↦ B j t (ofCompl μ ω) := by
    rw [Measure.ae_completion]
    exact ae_all_iff.mpr fun j ↦ (hB.brownian j).cont
  have hle : ∀ u, revealedRaw E S.reveal u ⊔ (@worldEnv _ _ _ S.measZ
      (fun ω : NullMeasurableSpace Ω μ ↦ S.ζ (ofCompl μ ω)) (fun j t ω ↦ B j t (ofCompl μ ω)) _ S.σx) ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)) := fun u ↦
    sup_le (revealedRaw_le E S.reveal u) (hW.trans ((MeasurableSpace.comap_mono
      (otherSigma_le S)).trans (measurable_ofCompl (μ := μ)).comap_le))
  have hR := indep_rightLimit (μ := μ.completion)
    (X := fun (j : S.Jv) t (ω : NullMeasurableSpace Ω μ) ↦ B j t (ofCompl μ ω))
    (fun j t ↦ (hBm j t).comp (measurable_ofCompl (μ := μ))) hcont
    (fun N hN ↦ NullMeasurableSet.of_null hN) _ hle hind s
  refine indep_of_indep_of_le_left hR (le_iInf₂ fun u hu ↦ sup_le ?_ ?_)
  · unfold revealed
    rw [Filtration.rightCont_eq]
    exact (iInf₂_le u hu).trans (sup_le_sup_right le_sup_left _)
  · exact le_sup_right.trans le_sup_left

include S in
/-- **Native output support at the printed Scope (06.13.1).** -/
theorem PrintedScope.wordSupport : WordSupport E a := by
  intro H m word hword L U s hLs hsU hsH hsep hrel
  let _ := S.measZ
  have hM := revealedRun_matches S
  have hpos : 0 < μ.completion (wordCell (revealedRun S) a H word L U) := by
    refine A907OutputSupport.native_output_support (revealedRun S)
      (A897NativeProbability.LocalComplete.complete_floorOnly _) a
      (fun ω : NullMeasurableSpace Ω μ ↦ S.ζ (ofCompl μ ω))
      (S.ζ_measurable.comp (measurable_ofCompl (μ := μ)))
      (fun t h z ↦ clip (fun b ↦ (E.observed.member b).sensed) (S.Φ t h z))
      ((clip_measurable _).comp S.Φ_measurable) (fun t h ω ↦ rfl) ?_ S.σx S.activity_loading
      S.Jv S.σv S.value_loading S.value_drivers S.posDef (revealed_joint S) S.c S.ℓ S.c_nonneg
      S.ℓ_ne S.output ?_ H m word hword L U s hLs hsU hsH hsep ?_
    · rw [Measure.ae_completion]
      filter_upwards [S.bounded] with ω hω h T
      obtain ⟨U', hU'⟩ := hω h T
      exact ⟨U', fun t ht ↦ (clip_norm_le _ _).trans (hU' t ht)⟩
    · have hst := hM.start
      rw [Measure.ae_completion] at hst ⊢
      filter_upwards [hst, S.start] with ω h0 hs i hi
      rw [h0 a]
      exact hs i hi
    · intro k hk
      have h := hrel k hk
      rwa [← Measure.completion_apply] at h
  have hid := revealedRun_identifies S
  have hae : wordCell (lift E) a H word L U =ᵐ[μ.completion] wordCell (revealedRun S) a H word L U := by
    filter_upwards [hid] with ω h
    change ((∀ k : Fin m, ∃ t ∈ Ioo (L k) (U k),
        ((lift E).observed.records H ω a false).val.val k = (t, Sum.inl (word k))) ∧
      ∀ k, m ≤ k → ((lift E).observed.records H ω a false).val.val k =
        emptyActionSlot (Fin (N a))) = ((∀ k : Fin m, ∃ t ∈ Ioo (L k) (U k),
        ((revealedRun S).observed.records H ω a false).val.val k = (t, Sum.inl (word k))) ∧
      ∀ k, m ≤ k → ((revealedRun S).observed.records H ω a false).val.val k =
        emptyActionSlot (Fin (N a)))
    rw [h.2 H a]
  rw [← measure_congr hae] at hpos
  have h := Measure.completion_apply μ (wordCell E a H word L U)
  rw [← h]
  exact hpos

end
end MindFormal.A920UnfilteredScope
