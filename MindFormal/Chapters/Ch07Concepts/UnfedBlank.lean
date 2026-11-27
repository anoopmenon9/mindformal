import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Equations.BoxCoefficients
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 7's (Concepts) unfed blank (10.16, repetition is insufficient; 10.17 (CC9.10)): at a state
where a content h has zero activity, traces, incoming row and outgoing column and receives no input
and no focus, every drift of those coordinates vanishes save the basal residue's activity term; a
noise-free comparison path of the complete drift under presentations that never feed or focus h
keeps them zero, the blank's coordinates solving an equation whose drift is Lipschitz on the bounded
physical states the path visits, of which zero is a solution; and permutation invariance of a
recruitment read's law makes the events "h is the unique recruited candidate" equiprobable.
Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- (CC9.10): at a blank h (zero activity, traces, row and column, no input and no focus), every
II drift of its row and column, its D4 trace drifts and its III value drifts vanish, its transformed
input is ψ(𝓡(0)), its activity drift is ν[ψ(𝓡(0))/𝒫−g]₊, zero when ψ(𝓡(0)) ≤ g𝒫. -/
theorem blank_drifts {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (h : Fin N) (hx : mindActivity s h = 0)
    (hr : ∀ l, mindTrace s h l = 0) (hrow : ∀ j, mindRelation s h j = 0)
    (hcol : ∀ j, mindRelation s j h = 0) (hu : u h = 0) (hq : q h = 0) :
    (∀ j, assembledDrift I.drift u q s (.inl (h, j)) = 0) ∧
    (∀ j, assembledDrift I.drift u q s (.inl (j, h)) = 0) ∧
    (∀ l, assembledDrift I.drift u q s (.inr (.inr (.inr (h, l)))) = 0) ∧
    (∀ b a, assembledDrift I.drift u q s (.inr (.inr (.inl (h, b, a)))) = 0) ∧
    assembledInputs I.drift u q s h = I.transform.ψ (I.residue (fun _ ↦ 0)) ∧
    assembledDrift I.drift u q s (.inr (.inl h)) = I.activity.ν *
      max (I.transform.ψ (I.residue (fun _ ↦ 0)) /
        pool I.activity.σ (assembledInputs I.drift u q s) - I.activity.g) 0 ∧
    (I.transform.ψ (I.residue (fun _ ↦ 0)) ≤
        I.activity.g * pool I.activity.σ (assembledInputs I.drift u q s) →
      assembledDrift I.drift u q s (.inr (.inl h)) = 0) := by
  have htr : mindTrace s h = 0 := funext hr
  have hc : I.presence (mindTrace s h) = 0 := by rw [htr]; exact A.presence_zero
  have he : I.drive (u h) (q h) (mindValue s h) = 0 := by rw [hu, hq]; exact A.drive_zero _
  have hJ : assembledInputs I.drift u q s h = I.transform.ψ (I.residue (fun _ ↦ 0)) := by
    simp only [assembledInputs, rawInput]
    change I.transform.ψ (I.drive (u h) (q h) (mindValue s h) + I.residue (mindTrace s h) +
      ∑ j, mindRelation s h j * mindActivity s j) = _
    rw [he, htr]
    simp [hrow]
    rfl
  have hP : 0 < pool I.activity.σ (assembledInputs I.drift u q s) :=
    pool_pos _ _ I.activity.σ_pos fun j ↦ I.transform.nonneg _
  have hact : assembledDrift I.drift u q s (.inr (.inl h)) = I.activity.ν *
      max (I.transform.ψ (I.residue (fun _ ↦ 0)) /
        pool I.activity.σ (assembledInputs I.drift u q s) - I.activity.g) 0 := by
    change I.activity.ν * (normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift u q s) h - mindActivity s h) = _
    rw [hx, sub_zero, normalizedTarget, hJ]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun l ↦ ?_, fun b a ↦ ?_, hJ, hact, fun hle ↦ ?_⟩
  · rw [relation_drift_eq]
    simp only [structuralBracket]
    change _ * ((1 - I.β) * I.presence (mindTrace s j) *
      (I.drive (u h) (q h) (mindValue s h) - ∑ l, mindRelation s h l * mindActivity s l) +
      I.β * mindActivity s h * (I.presence (mindTrace s j) - mindRelation s h j)) = 0
    simp [he, hrow, hx]
  · rw [relation_drift_eq]
    simp only [structuralBracket]
    change _ * ((1 - I.β) * I.presence (mindTrace s h) * _ +
      I.β * mindActivity s j * (I.presence (mindTrace s h) - mindRelation s j h)) = 0
    simp [hc, hcol]
  · change I.rate l * (mindActivity s h - mindTrace s h l) = 0
    rw [hx, hr]; ring
  · rw [valueDrift_eq]
    change I.presence (mindTrace s h) * _ * _ = 0
    rw [hc]; ring
  · rw [hact, max_eq_right (by rw [sub_nonpos, div_le_iff₀ hP]; linarith), mul_zero]

/-- The blank's own coordinates: its activity, its traces, its incoming row and its outgoing
column. -/
def blankCoord (h : Fin N) : CoordinateIndex (Fin N) n T Λ → Prop :=
  Sum.elim (fun ij ↦ ij.1 = h ∨ ij.2 = h)
    (Sum.elim (fun i ↦ i = h) (Sum.elim (fun _ ↦ False) (fun il ↦ il.1 = h)))

/-- The state s with the blank's coordinates replaced by y's. -/
def blankMerge (h : Fin N) (s y : MindState (Fin N) n T Λ) : MindState (Fin N) n T Λ :=
  fun c ↦ if blankCoord h c then y c else s c

/-- The blank's coordinates of y, every other coordinate zero. -/
def blankMask (h : Fin N) (y : MindState (Fin N) n T Λ) : MindState (Fin N) n T Λ :=
  fun c ↦ if blankCoord h c then y c else 0

omit [Fintype T] [Fintype Λ] in
theorem blankMerge_mask (h : Fin N) (s : MindState (Fin N) n T Λ) :
    blankMerge h s (blankMask h s) = s := by
  funext c; simp only [blankMerge, blankMask]; split_ifs <;> rfl

theorem blankMerge_lipschitz (h : Fin N) (s : MindState (Fin N) n T Λ) :
    LipschitzWith 1 (blankMerge h s) := by
  refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro c
  simp only [blankMerge]
  split_ifs
  · exact dist_le_pi_dist y y' c
  · simp

theorem blankMask_lipschitz (h : Fin N) :
    LipschitzWith 1 (blankMask (n := n) (T := T) (Λ := Λ) h) := by
  refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro c
  simp only [blankMask]
  split_ifs
  · exact dist_le_pi_dist y y' c
  · simp

/-- (CC9.10), the blank kept along a noise-free comparison: a path of the complete drift on [0,T]
with nonnegative inputs bounded by U, binary modes, nonnegative traces, presentations that never
feed or focus h (u_h=q_h=0) and a basal residue at most gσ (ψ(𝓡(0)) ≤ gσ), starting at the blank
(zero activity, traces, row and column of h), keeps those coordinates zero on [0,T]. -/
theorem blank_preserved {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) (h : Fin N)
    (s : ℝ → MindState (Fin N) n T Λ) (u q : ℝ → Fin N → ℝ) {Tm U : ℝ}
    (hs : ∀ t ∈ Icc 0 Tm, HasDerivAt s (assembledDrift I.drift (u t) (q t) (s t)) t)
    (hin : ∀ t ∈ Icc 0 Tm, 0 ≤ u t ∧ ‖u t‖ ≤ U ∧ ∀ i, q t i ∈ ({0, 1} : Set ℝ))
    (htr : ∀ t ∈ Icc 0 Tm, ∀ i l, 0 ≤ mindTrace (s t) i l)
    (hmem : ∀ t ∈ Icc 0 Tm, u t h = 0 ∧ q t h = 0)
    (hbasal : I.transform.ψ (I.residue (fun _ ↦ 0)) ≤ I.activity.g * I.activity.σ)
    (h0 : mindActivity (s 0) h = 0 ∧ (∀ l, mindTrace (s 0) h l = 0) ∧
      (∀ j, mindRelation (s 0) h j = 0) ∧ ∀ j, mindRelation (s 0) j h = 0) :
    ∀ t ∈ Icc 0 Tm, mindActivity (s t) h = 0 ∧ (∀ l, mindTrace (s t) h l = 0) ∧
      (∀ j, mindRelation (s t) h j = 0) ∧ ∀ j, mindRelation (s t) j h = 0 := by
  have hd : PhysicalCoefficientRegularity I.drift :=
    canonicalPresence_regular_of_primitives I.drift A.regular A.presence_derivative_lipschitz
  have hcont : ContinuousOn s (Icc 0 Tm) := fun t ht ↦ (hs t ht).continuousAt.continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set K := fullBoxLipschitz I.drift hd U R
  set box : Set (MindState (Fin N) n T Λ) := {y | ‖y‖ ≤ R ∧ ∀ i, 0 ≤ mindTrace y i}
  set v : ℝ → MindState (Fin N) n T Λ → MindState (Fin N) n T Λ := fun t y ↦
    blankMask h (assembledDrift I.drift (u t) (q t) (blankMerge h (s t) y))
  set S : ℝ → Set (MindState (Fin N) n T Λ) := fun t ↦ blankMerge h (s t) ⁻¹' box
  have hzero : ∀ t ∈ Icc 0 Tm, v t 0 = 0 := by
    intro t ht
    set σs := blankMerge h (s t) 0
    have hx : mindActivity σs h = 0 := by simp [σs, blankMerge, mindActivity, blankCoord]
    have hr : ∀ l, mindTrace σs h l = 0 := fun l ↦ by
      simp [σs, blankMerge, mindTrace, blankCoord]
    have hrow : ∀ j, mindRelation σs h j = 0 := fun j ↦ by
      simp [σs, blankMerge, mindRelation, blankCoord]
    have hcol : ∀ j, mindRelation σs j h = 0 := fun j ↦ by
      simp [σs, blankMerge, mindRelation, blankCoord]
    obtain ⟨d1, d2, d3, -, -, -, d7⟩ :=
      blank_drifts A (u t) (q t) σs h hx hr hrow hcol (hmem t ht).1 (hmem t ht).2
    have hJn : ∀ j, 0 ≤ assembledInputs I.drift (u t) (q t) σs j := fun j ↦ I.transform.nonneg _
    have hP : I.activity.σ ≤ pool I.activity.σ (assembledInputs I.drift (u t) (q t) σs) :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hJn j)
    have hact := d7 (hbasal.trans (mul_le_mul_of_nonneg_left hP I.activity.g_pos.le))
    funext c
    simp only [v, blankMask, Pi.zero_apply]
    split_ifs with hc
    · rcases c with ⟨i, j⟩ | (i | (iba | ⟨i, l⟩))
      · rcases hc with hc | hc
        · simp only at hc; subst hc; exact d1 j
        · simp only at hc; subst hc; exact d2 i
      · simp only [blankCoord, Sum.elim_inr, Sum.elim_inl] at hc; subst hc; exact hact
      · simp [blankCoord] at hc
      · simp only [blankCoord, Sum.elim_inr] at hc; subst hc; exact d3 l
    · rfl
  have hlip : ∀ t ∈ Ico 0 Tm, LipschitzOnWith (1 * (K * 1)) (v t) (S t) := by
    intro t ht
    have ht' : t ∈ Icc 0 Tm := Ico_subset_Icc_self ht
    have hD : LipschitzOnWith K (assembledDrift I.drift (u t) (q t)) box :=
      physicalDrift_box_lipschitz I.drift hd (u t) (q t) (hin t ht').2.1 (hin t ht').1
        (hin t ht').2.2
    exact ((blankMask_lipschitz h).lipschitzOnWith (s := univ)).comp
      (hD.comp ((blankMerge_lipschitz h (s t)).lipschitzOnWith) fun y hy ↦ hy)
      (mapsTo_univ _ _)
  have hf : ContinuousOn (fun t ↦ blankMask h (s t)) (Icc 0 Tm) :=
    (blankMask_lipschitz h).continuous.comp_continuousOn hcont
  have hf' : ∀ t ∈ Ico 0 Tm, HasDerivWithinAt (fun t ↦ blankMask h (s t))
      (v t (blankMask h (s t))) (Ici t) t := by
    intro t ht
    have hst := hs t (Ico_subset_Icc_self ht)
    simp only [v, blankMerge_mask]
    refine (hasDerivAt_pi.2 fun c ↦ ?_).hasDerivWithinAt
    simp only [blankMask]
    split_ifs
    · exact hasDerivAt_pi.1 hst c
    · exact hasDerivAt_const t 0
  have hfs : ∀ t ∈ Ico 0 Tm, blankMask h (s t) ∈ S t := by
    intro t ht
    have ht' : t ∈ Icc 0 Tm := Ico_subset_Icc_self ht
    change blankMerge h (s t) (blankMask h (s t)) ∈ box
    rw [blankMerge_mask]
    exact ⟨hR t ht', fun i l ↦ htr t ht' i l⟩
  have hgs : ∀ t ∈ Ico 0 Tm, (0 : MindState (Fin N) n T Λ) ∈ S t := by
    intro t ht
    have ht' : t ∈ Icc 0 Tm := Ico_subset_Icc_self ht
    refine ⟨?_, fun i l ↦ ?_⟩
    · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hR t ht'))).2 fun c ↦ ?_
      simp only [blankMerge]
      split_ifs
      · simpa using (norm_nonneg _).trans (hR t ht')
      · exact (norm_le_pi_norm (s t) c).trans (hR t ht')
    · change 0 ≤ blankMerge h (s t) 0 (.inr (.inr (.inr (i, l))))
      simp only [blankMerge]
      split_ifs
      · exact le_rfl
      · exact htr t ht' i l
  have hg' : ∀ t ∈ Ico 0 Tm, HasDerivWithinAt (fun _ ↦ (0 : MindState (Fin N) n T Λ))
      (v t ((fun _ ↦ (0 : MindState (Fin N) n T Λ)) t)) (Ici t) t := by
    intro t ht
    rw [hzero t (Ico_subset_Icc_self ht)]
    exact hasDerivWithinAt_const _ _ _
  have h00 : blankMask h (s 0) = 0 := by
    obtain ⟨ha, hr, hrow, hcol⟩ := h0
    funext c
    simp only [blankMask, Pi.zero_apply]
    split_ifs with hc
    · rcases c with ⟨i, j⟩ | (i | (iba | ⟨i, l⟩))
      · rcases hc with hc | hc
        · simp only at hc; subst hc; exact hrow j
        · simp only at hc; subst hc; exact hcol i
      · simp only [blankCoord, Sum.elim_inr, Sum.elim_inl] at hc; subst hc; exact ha
      · simp [blankCoord] at hc
      · simp only [blankCoord, Sum.elim_inr] at hc; subst hc; exact hr l
    · rfl
  have heq := ODE_solution_unique_of_mem_Icc_right hlip hf hf' hfs continuousOn_const hg' hgs h00
  intro t ht
  have hm : blankMask h (s t) = 0 := heq ht
  have hc : ∀ c, blankCoord h c → s t c = 0 := fun c hc ↦ by
    have := congrFun hm c
    simpa [blankMask, hc] using this
  exact ⟨hc (.inr (.inl h)) rfl, fun l ↦ hc (.inr (.inr (.inr (h, l)))) rfl,
    fun j ↦ hc (.inl (h, j)) (Or.inl rfl), fun j ↦ hc (.inl (j, h)) (Or.inr rfl)⟩

/-- Exchangeable candidates: if for every pair of candidates a measure-preserving relabelling of the
sample space carries the recruited set to its image under their swap, the events "a is the unique
recruited candidate" are pairwise disjoint and equiprobable, each of chance at most 1/(M+1). -/
theorem exchangeable_recruitment {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω')
    [IsProbabilityMeasure μ] {M : ℕ} (Rec : Ω' → Set (Fin (M + 1)))
    (π : Fin (M + 1) → Fin (M + 1) → Ω' → Ω') (hπ : ∀ a b, MeasurePreserving (π a b) μ μ)
    (hRec : ∀ a b ω, Rec (π a b ω) = Equiv.swap a b '' Rec ω)
    (hm : ∀ a, MeasurableSet {ω | Rec ω = {a}}) :
    Pairwise (fun a b ↦ Disjoint {ω | Rec ω = {a}} {ω | Rec ω = {b}}) ∧
    (∀ a b, μ.real {ω | Rec ω = {a}} = μ.real {ω | Rec ω = {b}}) ∧
    ∀ a, μ.real {ω | Rec ω = {a}} ≤ 1 / (M + 1) := by
  have hdisj : Pairwise (fun a b ↦ Disjoint {ω | Rec ω = {a}} {ω | Rec ω = {b}}) := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω ha hb ↦ hab ?_
    have : ({a} : Set (Fin (M + 1))) = {b} := (show Rec ω = {a} from ha).symm.trans hb
    exact Set.singleton_injective this
  have hpre : ∀ a b, π a b ⁻¹' {ω | Rec ω = {a}} = {ω | Rec ω = {b}} := by
    intro a b
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hRec]
    constructor
    · intro h
      have := congrArg (Equiv.swap a b '' ·) h
      simpa [Set.image_image, Equiv.swap_apply_self] using this
    · intro h; rw [h]; simp
  have heq : ∀ a b, μ.real {ω | Rec ω = {a}} = μ.real {ω | Rec ω = {b}} := by
    intro a b
    rw [← hpre a b, measureReal_def, measureReal_def,
      (hπ a b).measure_preimage (hm a).nullMeasurableSet]
  refine ⟨hdisj, heq, fun a ↦ ?_⟩
  have hsum : ∑ b, μ.real {ω | Rec ω = {b}} ≤ 1 := by
    rw [← measureReal_iUnion_fintype hdisj hm]
    exact measureReal_le_one
  have : ∑ b, μ.real {ω | Rec ω = {b}} = (M + 1) * μ.real {ω | Rec ω = {a}} := by
    rw [Finset.sum_congr rfl fun b _ ↦ (heq b a)]
    simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end
end MindFormal
