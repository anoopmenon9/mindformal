import MindFormal.Run.A920UnfilteredScope.Scope
import MindFormal.Run.A914PrimitiveLaw.Lift
import MindFormal.Run.A914PrimitiveLaw.Unique
import MindFormal.Run.A897NativeProbability.LocalComplete
import MindFormal.Tools.A920UnfilteredScope.RightLimit
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false

/-! The run carried onto the filtration of its primitives. On the completed
samples, the start, the world's randomness as revealed and the sources up to
each time, with every null set and right limits, form a filtration for which
the sources stay Brownian. The world clipped to its legal range is progressive
for it, so the complete native run of the experiment's members, start and world
exists there. Read on the usual augmentation, both it and the experiment match
one group, so by pathwise uniqueness they have the same path and records almost
surely. -/

namespace MindFormal.A920UnfilteredScope
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld
open A914PrimitiveLaw (ofCompl measurable_ofCompl augFiltration aug_brownian aug_null lift
  floorOnly_lift completeExperiment_enlarge floorOnly_enlarge Matches experiments_unique
  complFiltration preAug prod_le_prod)
open scoped NNReal ENNReal

/-- The world's input clipped to its legal range: nonnegative, silent off the sensed contents. -/
def clip {A : Type*} [Fintype A] {N : A → ℕ} (sensed : (a : A) → Finset (Fin (N a)))
    (x : GroupInput A N) : GroupInput A N :=
  fun a i ↦ if i ∈ sensed a then max 0 (x a i) else 0

section Clip
variable {A : Type*} [Fintype A] {N : A → ℕ} (sensed : (a : A) → Finset (Fin (N a)))

theorem clip_measurable : Measurable (clip sensed) :=
  Measurable.of_eval fun a ↦ Measurable.of_eval fun i ↦ by
    unfold clip
    split_ifs
    · exact measurable_const.max ((measurable_pi_apply i).comp (measurable_pi_apply a))
    · exact measurable_const

theorem clip_norm_le (x : GroupInput A N) : ‖clip sensed x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun a ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_
  have hx : ‖x a i‖ ≤ ‖x‖ := (norm_le_pi_norm (x a) i).trans (norm_le_pi_norm x a)
  rw [Real.norm_eq_abs] at hx
  unfold clip
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le ((abs_nonneg _).trans hx) ((le_abs_self _).trans hx)
  · simp

theorem clip_nonneg (x : GroupInput A N) : 0 ≤ clip sensed x := fun a i ↦ by
  unfold clip
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem clip_off (x : GroupInput A N) {a : A} {i : Fin (N a)} (h : i ∉ sensed a) :
    clip sensed x a i = 0 := by
  simp [clip, h]

theorem clip_eq {x : GroupInput A N} (hx : 0 ≤ x) (hoff : ∀ a i, i ∉ sensed a → x a i = 0) :
    clip sensed x = x := by
  funext a i
  unfold clip
  split_ifs with h
  · exact max_eq_right (hx a i)
  · exact (hoff a i h).symm

end Clip

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (𝒲 : Filtration ℝ≥0 mΩ)

/-- The start, the world's randomness revealed by `t` and every source up to `t`, on the
completed samples. -/
def revealedRaw (t : ℝ≥0) : MeasurableSpace (NullMeasurableSpace Ω μ) :=
  MeasurableSpace.comap (fun ω ↦ A759CompleteRestart.entering E.observed (ofCompl μ ω))
      inferInstance ⊔
    MeasurableSpace.comap (ofCompl μ) (𝒲 t) ⊔
    ⨆ (j : J) (s : ℝ≥0) (_ : s ≤ t),
      MeasurableSpace.comap (fun ω ↦ B j s (ofCompl μ ω)) inferInstance

theorem entering_compl_measurable :
    Measurable[MeasurableSpace.comap (ofCompl μ) (ℱ 0)]
      (fun ω : NullMeasurableSpace Ω μ ↦ A759CompleteRestart.entering E.observed (ofCompl μ ω)) :=
  (A759CompleteRestart.entering_measurable E.observed).comp (Measurable.of_comap_le le_rfl)

theorem revealedRaw_le (t : ℝ≥0) :
    revealedRaw E 𝒲 t ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)) := by
  have hc : MeasurableSpace.comap (ofCompl μ) mΩ ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)) :=
    (measurable_ofCompl (μ := μ)).comap_le
  refine sup_le (sup_le ?_ ((MeasurableSpace.comap_mono (𝒲.le t)).trans hc)) ?_
  · exact (entering_compl_measurable E).comap_le.trans
      ((MeasurableSpace.comap_mono (ℱ.le 0)).trans hc)
  · refine iSup_le fun j ↦ iSup₂_le fun s _ ↦ ?_
    exact (((hB.adapted j s).measurable.mono (ℱ.le s) le_rfl).comp
      (measurable_ofCompl (μ := μ))).comap_le

/-- The raw primitive filtration with every null set. -/
def revealedPre : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)) where
  seq t := revealedRaw E 𝒲 t ⊔ MeasurableSpace.generateFrom {S | μ.completion S = 0}
  mono' s t hst := by
    refine sup_le_sup_right (sup_le_sup (sup_le_sup_left
      (MeasurableSpace.comap_mono (𝒲.mono hst)) _) ?_) _
    exact iSup_mono fun j ↦ iSup₂_mono' fun u hu ↦ ⟨u, hu.trans hst, le_rfl⟩
  le' t := sup_le (revealedRaw_le E 𝒲 t)
    (MeasurableSpace.generateFrom_le fun _ hS ↦ NullMeasurableSet.of_null hS)

/-- **The primitive filtration**: the start, the world's randomness as revealed and the
sources, with every null set, right-continuous. -/
def revealed : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)) :=
  (revealedPre E 𝒲).rightCont

instance : (revealed E 𝒲).IsRightContinuous := by
  unfold revealed
  infer_instance

theorem revealed_null (S : Set (NullMeasurableSpace Ω μ)) (hS : μ.completion S = 0) :
    MeasurableSet[revealed E 𝒲 0] S :=
  Filtration.le_rightCont (revealedPre E 𝒲) 0 _
    (le_sup_right (a := revealedRaw E 𝒲 0) _ (MeasurableSpace.measurableSet_generateFrom hS))

theorem raw_le_revealed (t : ℝ≥0) : revealedRaw E 𝒲 t ≤ revealed E 𝒲 t :=
  le_sup_left.trans (Filtration.le_rightCont (revealedPre E 𝒲) t)

theorem revealed_le_aug (h𝒲 : ∀ t, 𝒲 t ≤ ℱ t) (t : ℝ≥0) :
    revealed E 𝒲 t ≤ augFiltration μ ℱ t := by
  have hraw : ∀ u, revealedRaw E 𝒲 u ≤ complFiltration μ ℱ u := by
    intro u
    change _ ≤ MeasurableSpace.comap (ofCompl μ) (ℱ u)
    refine sup_le (sup_le ?_ (MeasurableSpace.comap_mono (h𝒲 u))) ?_
    · exact (entering_compl_measurable E).comap_le.trans
        (MeasurableSpace.comap_mono (ℱ.mono zero_le))
    · refine iSup_le fun j ↦ iSup₂_le fun s hs ↦ ?_
      exact (((hB.adapted j s).measurable.mono (ℱ.mono hs) le_rfl).comp
        (Measurable.of_comap_le le_rfl)).comap_le
  have hpre : ∀ u, revealedPre E 𝒲 u ≤ preAug μ ℱ u := fun u ↦ sup_le_sup_right (hraw u) _
  unfold revealed augFiltration
  rw [Filtration.rightCont_eq, Filtration.rightCont_eq]
  exact iInf₂_mono fun u _ ↦ hpre u

theorem source_revealed (j : J) (t : ℝ≥0) :
    Measurable[revealed E 𝒲 t] (fun ω : NullMeasurableSpace Ω μ ↦ B j t (ofCompl μ ω)) := by
  have h : MeasurableSpace.comap (fun ω : NullMeasurableSpace Ω μ ↦ B j t (ofCompl μ ω))
      inferInstance ≤ revealedRaw E 𝒲 t :=
    le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le t (le_iSup_of_le (le_refl t) le_rfl)))
  exact Measurable.of_comap_le (h.trans (raw_le_revealed E 𝒲 t))

theorem entering_revealed :
    Measurable[revealed E 𝒲 0]
      (fun ω : NullMeasurableSpace Ω μ ↦ A759CompleteRestart.entering E.observed (ofCompl μ ω)) :=
  Measurable.of_comap_le ((le_sup_left.trans le_sup_left).trans (raw_le_revealed E 𝒲 0))

/-- **The sources stay Brownian for the primitive filtration.** -/
theorem revealed_brownian (h𝒲 : ∀ t, 𝒲 t ≤ ℱ t) :
    BrownianFiltration μ.completion (revealed E 𝒲) (fun j t ω ↦ B j t (ofCompl μ ω)) := by
  have h := aug_brownian hB
  exact ⟨h.brownian, fun j t ↦ (source_revealed E 𝒲 j t).stronglyMeasurable, h.joint_independent,
    fun s ↦ indep_of_indep_of_le_left (h.future_independent s) (revealed_le_aug E 𝒲 h𝒲 s)⟩

section Group
variable {E} {a : A} (S : PrintedScope E a)

/-- The world of the experiment, clipped to its legal range, read on any filtration
containing the primitive one. -/
def revealedWorld (𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)))
    (h𝒢 : ∀ t, revealed E S.reveal t ≤ 𝒢 t) :
    PrimitiveWorld μ.completion 𝒢 (fun b ↦ (E.observed.member b).sensed) where
  emit t h ω := clip (fun b ↦ (E.observed.member b).sensed) (S.Φ t h (S.ζ (ofCompl μ ω)))
  joint := by
    let _ := S.measZ
    exact (clip_measurable _).comp (S.Φ_measurable.comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (S.ζ_measurable.comp ((measurable_ofCompl (μ := μ)).comp
          (measurable_snd.comp measurable_snd))))))
  progressive t := by
    have hle : (S.reveal t : MeasurableSpace Ω) ≤ (𝒢 t : MeasurableSpace (NullMeasurableSpace Ω μ)) := by
      have h1 : MeasurableSpace.comap (ofCompl μ) (S.reveal t) ≤ revealed E S.reveal t :=
        (le_sup_right.trans le_sup_left).trans (raw_le_revealed E S.reveal t)
      rw [show MeasurableSpace.comap (ofCompl μ) (S.reveal t) = S.reveal t from
        MeasurableSpace.comap_id] at h1
      exact h1.trans (h𝒢 t)
    exact (clip_measurable _).comp ((S.progressive t).mono (prod_le_prod (prod_le_prod hle)) le_rfl)
  common_bound := by
    rw [Measure.ae_completion]
    filter_upwards [S.bounded] with ω hω h H
    obtain ⟨U, hU⟩ := hω h H
    exact ⟨max U 0, le_max_right _ _,
      fun t ht ↦ (clip_norm_le _ _).trans ((hU t ht).trans (le_max_left _ _))⟩
  nonnegative t h ω := clip_nonneg _ _
  off_sensed t h ω b i hi := clip_off _ _ hi

/-- The experiment's members, start and clipped world as a primitive group on any
filtration containing the primitive one. -/
def revealedGroup (𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)))
    (h𝒢 : ∀ t, revealed E S.reveal t ≤ 𝒢 t) : PrimitiveGroup μ.completion 𝒢 A N n V Λ J where
  member := E.observed.member
  admission := E.admitted
  start b ω := E.observed.path b 0 (ofCompl μ ω)
  start_measurable b := (((measurable_pi_apply b).comp (measurable_fst.comp
    (entering_revealed E S.reveal))).mono (h𝒢 0) le_rfl).stronglyMeasurable
  start_physical b := by
    rw [Measure.ae_completion]
    filter_upwards [E.observed.physical] with ω h
    exact h b 0
  release b ω := E.observed.release b (ofCompl μ ω)
  release_measurable b := ((measurable_pi_apply b).comp (measurable_fst.comp
    (measurable_snd.comp (entering_revealed E S.reveal)))).mono (h𝒢 0) le_rfl
  pulseRemaining b ω := E.observed.pulseRemaining b (ofCompl μ ω)
  pulse_measurable b := ((measurable_pi_apply b).comp (measurable_snd.comp
    (measurable_snd.comp (entering_revealed E S.reveal)))).mono (h𝒢 0) le_rfl
  world := revealedWorld S 𝒢 h𝒢

/-- **The run on the primitive filtration.** -/
def revealedRun : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
    (revealed_brownian E S.reveal S.reveal_le) :=
  A897NativeProbability.LocalComplete.completeRun (revealed_null E S.reveal)
    (revealedGroup S (revealed E S.reveal) fun _ ↦ le_rfl)

theorem revealedRun_matches : Matches (revealedGroup S (revealed E S.reveal) fun _ ↦ le_rfl)
    (revealedRun S) where
  floor := A897NativeProbability.LocalComplete.complete_floorOnly _
  member _ := rfl
  release _ := rfl
  pulse _ := rfl
  start := (A784CutWellPosed.canonicalRun (hB := revealed_brownian E S.reveal S.reveal_le)
    (revealed_null E S.reveal) (revealedGroup S (revealed E S.reveal) fun _ ↦ le_rfl)).initial
  world := .of_forall fun p _ _ ht ↦
    (A784CutWellPosed.canonicalRun (hB := revealed_brownian E S.reveal S.reveal_le)
      (revealed_null E S.reveal)
      (revealedGroup S (revealed E S.reveal) fun _ ↦ le_rfl)).rawInput_horizon ht p

end Group

/-- Actions up to `t` read the same at any two horizons from `t`. -/
theorem actionPast_records (r : ObservedContinuation μ ℱ A N n V Λ J) {S T t : ℝ≥0}
    (hS : t ≤ S) (hT : t ≤ T) (ω : Ω) (b : A) :
    actionPast t (r.records S ω b false).val = actionPast t (r.records T ω b false).val := by
  wlog hST : S ≤ T generalizing S T
  · exact (this hT hS (le_of_not_ge hST)).symm
  rw [r.records_prefix hST ω b]
  exact GroupsWorld.actionPast_censorHistory (r.records T ω b false).property hS

section Identify
variable {E} {a : A} (S : PrintedScope E a)

/-- **The experiment is its run on the primitive filtration**: the same path and records,
almost surely. -/
theorem revealedRun_identifies :
    ∀ᵐ ω ∂μ.completion, (∀ b t, (lift E).observed.path b t ω = (revealedRun S).observed.path b t ω) ∧
      ∀ H b, (lift E).observed.records H ω b = (revealedRun S).observed.records H ω b := by
  have hM := revealedRun_matches S
  let G := revealedGroup S (augFiltration μ ℱ) (revealed_le_aug E S.reveal S.reveal_le)
  have hM₂ : Matches G (completeExperiment_enlarge (revealed_le_aug E S.reveal S.reveal_le)
      (aug_brownian hB) (revealedRun S)) :=
    { floor := floorOnly_enlarge _ _ _ hM.floor
      member := hM.member
      release := hM.release
      pulse := hM.pulse
      start := hM.start
      world := hM.world }
  have hM₁ : Matches G (lift E) :=
    { floor := floorOnly_lift E S.floor
      member := fun _ ↦ rfl
      release := fun _ ↦ rfl
      pulse := fun _ ↦ rfl
      start := .of_forall fun _ _ ↦ rfl
      world := .of_forall fun (ω : Ω) H t ht ↦ by
        change E.observed.input t ω = clip _ (S.Φ t (fun b ↦ actionPast t
          (E.observed.records H ω b false).val) (S.ζ ω))
        have hx := E.receipts.actual t ω
        rw [S.emit] at hx
        have hh : (fun b ↦ actionPast t (E.observed.records ⌈t⌉₊ ω b false).val) =
            fun b ↦ actionPast t (E.observed.records H ω b false).val :=
          funext fun b ↦ actionPast_records E.observed (Nat.le_ceil t) ht ω b
        rw [hh] at hx
        rw [← hx]
        exact (clip_eq _ (E.observed.input_nonnegative t ω)
          fun b i hi ↦ E.observed.input_sensed t ω b i hi).symm }
  filter_upwards [experiments_unique aug_null hM₁ hM₂] with ω h
  exact ⟨h.1, h.2⟩

end Identify

end
end MindFormal.A920UnfilteredScope
