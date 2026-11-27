import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
RC4 paragraph 2: a learning landscape and the circulation of the average write. A continuous
1-form ω on an open connected set U is exact (ω = dV on U) exactly when its integral around every
closed polygon in U is zero; and an exact form has zero integral around every closed piecewise
smooth curve in U. With a metric 𝖦 the average write b is a landscape b = -𝖦∇V exactly when the
1-form -𝖦⁻¹b·dZ is exact; for a family of averages indexed by preparations, one landscape for all
exactly when the family is a single function of the learned state (closure) whose form has zero
circulation.
-/

namespace MindFormal
noncomputable section
open Set Filter
open scoped Topology unitInterval

section Circulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- RC4: a path in U built from segments in U by concatenation and reversal (a polygon). -/
inductive PolygonIn (U : Set E) : {a b : E} → Path a b → Prop
  | seg {a b : E} : segment ℝ a b ⊆ U → PolygonIn U (Path.segment a b)
  | trans {a b c : E} {γ : Path a b} {γ' : Path b c} :
      PolygonIn U γ → PolygonIn U γ' → PolygonIn U (γ.trans γ')
  | symm {a b : E} {γ : Path a b} : PolygonIn U γ → PolygonIn U γ.symm

/-- RC4: a path in U built by concatenation and reversal from pieces in U that are
differentiable at every interior time and along which ω is integrable (a piecewise smooth
curve). -/
inductive PieceSmoothIn (ω : E → E →L[ℝ] ℝ) (U : Set E) : {a b : E} → Path a b → Prop
  | piece {a b : E} (γ : Path a b) : range γ ⊆ U → (∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ γ.extend t) → CurveIntegrable ω γ → PieceSmoothIn ω U γ
  | trans {a b c : E} {γ : Path a b} {γ' : Path b c} :
      PieceSmoothIn ω U γ → PieceSmoothIn ω U γ' → PieceSmoothIn ω U (γ.trans γ')
  | symm {a b : E} {γ : Path a b} : PieceSmoothIn ω U γ → PieceSmoothIn ω U γ.symm

theorem PolygonIn.integrable {U : Set E} {ω : E → E →L[ℝ] ℝ} (hω : ContinuousOn ω U)
    {a b : E} {γ : Path a b} (h : PolygonIn U γ) : CurveIntegrable ω γ := by
  induction h with
  | @seg a b hs =>
    rw [curveIntegrable_segment]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    have hmap : MapsTo (fun t : ℝ ↦ AffineMap.lineMap a b t) (Icc 0 1) U := fun t ht ↦
      hs (by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩)
    exact ((hω.comp AffineMap.lineMap_continuous.continuousOn hmap).clm_apply continuousOn_const)
  | trans _ _ h1 h2 => exact h1.trans h2
  | symm _ h => exact h.symm

/-- RC4: along a segment in U on which V has derivative ω, the integral of ω is V b - V a. -/
theorem curveIntegral_segment_exact {U : Set E} {ω : E → E →L[ℝ] ℝ} (hω : ContinuousOn ω U)
    {V : E → ℝ} (hV : ∀ z ∈ U, HasFDerivAt V (ω z) z) {a b : E} (hs : segment ℝ a b ⊆ U) :
    ∫ᶜ x in Path.segment a b, ω x = V b - V a := by
  rw [curveIntegral_segment]
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap a b t ∈ U :=
    hs (by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩)
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ ↦ AffineMap.lineMap a b s) (b - a) t := by
    have h := ((hasDerivAt_id t).smul_const (b - a)).const_add a
    convert h using 1
    · funext s; simp [AffineMap.lineMap_apply_module', add_comm]
    · simp
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ V (AffineMap.lineMap a b s))
      (ω (AffineMap.lineMap a b t) (b - a)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact (hV _ (hmem t ht)).comp_hasDerivAt t (hl t)
  have hint : IntervalIntegrable (fun t ↦ ω (AffineMap.lineMap a b t) (b - a)) MeasureTheory.volume
      0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hω.comp AffineMap.lineMap_continuous.continuousOn hmem).clm_apply continuousOn_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

/-- RC4: an exact form integrates along every polygon in U to the potential's difference. -/
theorem curveIntegral_polygon_exact {U : Set E} {ω : E → E →L[ℝ] ℝ} (hω : ContinuousOn ω U)
    {V : E → ℝ} (hV : ∀ z ∈ U, HasFDerivAt V (ω z) z) {a b : E} {γ : Path a b}
    (h : PolygonIn U γ) : ∫ᶜ x in γ, ω x = V b - V a := by
  induction h with
  | seg hs => exact curveIntegral_segment_exact hω hV hs
  | trans h1 h2 ih1 ih2 =>
    rw [curveIntegral_trans (h1.integrable hω) (h2.integrable hω), ih1, ih2]; ring
  | symm _ ih => rw [curveIntegral_symm, ih]; ring

/-- RC4: an exact form integrates along every piecewise smooth curve in U, its pieces
differentiable inside, to the potential's difference. -/
theorem curveIntegral_pieceSmooth_exact {U : Set E} {ω : E → E →L[ℝ] ℝ}
    {V : E → ℝ} (hV : ∀ z ∈ U, HasFDerivAt V (ω z) z) {a b : E} {γ : Path a b}
    (h : PieceSmoothIn ω U γ) : CurveIntegrable ω γ ∧ ∫ᶜ x in γ, ω x = V b - V a := by
  induction h with
  | @piece a b γ hr hd hi =>
    refine ⟨hi, ?_⟩
    rw [curveIntegral_def]
    have hmem (t : ℝ) : γ.extend t ∈ U := hr (by
      rw [Path.extend]; exact ⟨_, rfl⟩)
    have hcont : ContinuousOn (fun t ↦ V (γ.extend t)) (Icc 0 1) := by
      intro t _
      exact ((hV _ (hmem t)).continuousAt.comp γ.continuous_extend.continuousAt).continuousWithinAt
    have hder : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ V (γ.extend s))
        (curveIntegralFun ω γ t) t := by
      intro t ht
      rw [curveIntegralFun_def, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact (hV _ (hmem t)).comp_hasDerivAt t (hd t ht).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder hi]
    simp
  | trans h1 h2 ih1 ih2 =>
    refine ⟨ih1.1.trans ih2.1, ?_⟩
    rw [curveIntegral_trans ih1.1 ih2.1, ih1.2, ih2.2]; ring
  | symm _ ih =>
    refine ⟨ih.1.symm, ?_⟩
    rw [curveIntegral_symm, ih.2]; ring

/-- RC4: if every closed polygon in an open connected U has zero integral of a continuous ω, then
ω is exact on U: some V has derivative ω at every point of U. -/
theorem exact_of_polygon_circulation {U : Set E} (hU : IsOpen U) (hUc : IsConnected U)
    {ω : E → E →L[ℝ] ℝ} (hω : ContinuousOn ω U)
    (hcirc : ∀ a (γ : Path a a), PolygonIn U γ → ∫ᶜ x in γ, ω x = 0) :
    ∃ V : E → ℝ, ∀ z ∈ U, HasFDerivAt V (ω z) z := by
  obtain ⟨z0, hz0⟩ := hUc.nonempty
  set R := {y | ∃ γ : Path z0 y, PolygonIn U γ} with hR
  have hwd : ∀ y (γ1 γ2 : Path z0 y), PolygonIn U γ1 → PolygonIn U γ2 →
      ∫ᶜ x in γ1, ω x = ∫ᶜ x in γ2, ω x := by
    intro y γ1 γ2 h1 h2
    have := hcirc z0 (γ1.trans γ2.symm) (h1.trans h2.symm)
    rw [curveIntegral_trans (h1.integrable hω) (h2.symm.integrable hω), curveIntegral_symm] at this
    linarith
  have hseg (y y' : E) (ε : ℝ) (hb : Metric.ball y ε ⊆ U) (hy : y ∈ Metric.ball y ε)
      (hy' : y' ∈ Metric.ball y ε) : segment ℝ y y' ⊆ U :=
    ((convex_ball y ε).segment_subset hy hy').trans hb
  have hseg' (y y' : E) (ε : ℝ) (hb : Metric.ball y ε ⊆ U) (hy : y ∈ Metric.ball y ε)
      (hy' : y' ∈ Metric.ball y ε) : segment ℝ y' y ⊆ U :=
    ((convex_ball y ε).segment_subset hy' hy).trans hb
  have hz0R : z0 ∈ R := ⟨Path.segment z0 z0, .seg (by simp [hz0])⟩
  have hreach : U ⊆ R := by
    by_contra hne
    obtain ⟨w, hwU, hwR⟩ := not_subset.mp hne
    set u := {y | ∃ ε > 0, Metric.ball y ε ⊆ U ∧ Metric.ball y ε ⊆ R} with hu
    set v := {y | ∃ ε > 0, Metric.ball y ε ⊆ U ∧ Metric.ball y ε ⊆ Rᶜ} with hv
    have hopen (P : Set E) : IsOpen {y | ∃ ε > 0, Metric.ball y ε ⊆ U ∧ Metric.ball y ε ⊆ P} := by
      rw [Metric.isOpen_iff]
      rintro y ⟨ε, hε, h1, h2⟩
      refine ⟨ε / 2, half_pos hε, fun y' hy' ↦ ⟨ε / 2, half_pos hε, ?_, ?_⟩⟩
      · exact (Metric.ball_subset_ball' (by rw [Metric.mem_ball] at hy'; linarith)).trans h1
      · exact (Metric.ball_subset_ball' (by rw [Metric.mem_ball] at hy'; linarith)).trans h2
    have hcover : U ⊆ u ∪ v := by
      intro y hy
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU y hy
      have hyc : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
      by_cases hyR : y ∈ R
      · left
        refine ⟨ε, hε, hb, fun y' hy' ↦ ?_⟩
        obtain ⟨γ, hγ⟩ := hyR
        exact ⟨γ.trans (Path.segment y y'), hγ.trans (.seg (hseg y y' ε hb hyc hy'))⟩
      · right
        refine ⟨ε, hε, hb, fun y' hy' hy'R ↦ hyR ?_⟩
        obtain ⟨γ, hγ⟩ := hy'R
        exact ⟨γ.trans (Path.segment y' y), hγ.trans (.seg (hseg' y y' ε hb hyc hy'))⟩
    have hu0 : (U ∩ u).Nonempty := by
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU z0 hz0
      refine ⟨z0, hz0, ε, hε, hb, fun y' hy' ↦ ?_⟩
      exact ⟨Path.segment z0 y', .seg (hseg z0 y' ε hb (Metric.mem_ball_self hε) hy')⟩
    have hv0 : (U ∩ v).Nonempty := by
      have hwv := hcover hwU
      rcases hwv with ⟨ε, hε, _, h2⟩ | hwv
      · exact absurd (h2 (Metric.mem_ball_self hε)) hwR
      · exact ⟨w, hwU, hwv⟩
    obtain ⟨y, -, ⟨ε, hε, -, h1⟩, ⟨ε', hε', -, h2⟩⟩ :=
      hUc.isPreconnected u v (hopen R) (hopen Rᶜ) hcover hu0 hv0
    exact h2 (Metric.mem_ball_self hε') (h1 (Metric.mem_ball_self hε))
  classical
  let V : E → ℝ := fun y ↦ if h : ∃ γ : Path z0 y, PolygonIn U γ then
    ∫ᶜ x in Classical.choose h, ω x else 0
  have hVγ : ∀ y (γ : Path z0 y), PolygonIn U γ → V y = ∫ᶜ x in γ, ω x := by
    intro y γ hγ
    have h : ∃ γ : Path z0 y, PolygonIn U γ := ⟨γ, hγ⟩
    simp only [V, h, ↓reduceDIte]
    exact hwd y _ γ (Classical.choose_spec h) hγ
  refine ⟨V, fun y hy ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hreach hy
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU y hy
  have hloc : ∀ y' ∈ Metric.ball y ε, V y' = V y + ∫ᶜ x in Path.segment y y', ω x := by
    intro y' hy'
    have hs := hseg y y' ε hb (Metric.mem_ball_self hε) hy'
    rw [hVγ y' (γ.trans (Path.segment y y')) (hγ.trans (.seg hs)), hVγ y γ hγ,
      curveIntegral_trans (hγ.integrable hω) ((PolygonIn.seg hs).integrable hω)]
  have hcont : ∀ᶠ z in 𝓝 y, ContinuousAt ω z := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hω.continuousAt (hU.mem_nhds hz)
  have hd := (HasFDerivAt.curveIntegral_segment_source' (a := y) hcont).const_add (V y)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds y hε] with y' hy'
  exact hloc y' hy'

end Circulation

section Landscape

variable {k : ℕ}

/-- RC4: the 1-form -𝖦⁻¹b·dZ of an average write b with metric 𝖦 (an invertible map). -/
def writeForm (G : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (b : (Fin k → ℝ) → (Fin k → ℝ))
    (Z : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  -(∑ j, (G.symm (b Z) j) • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ))

/-- RC4: b is a landscape on U with metric 𝖦 and potential V: V is differentiable at every point
of U and b = -𝖦∇V there, ∇V the coordinate gradient. -/
def IsLandscape (G : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (b : (Fin k → ℝ) → (Fin k → ℝ))
    (U : Set (Fin k → ℝ)) (V : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ Z ∈ U, DifferentiableAt ℝ V Z ∧ b Z = -G (fun j ↦ fderiv ℝ V Z (Pi.single j 1))

theorem clm_eq_of_single {L L' : (Fin k → ℝ) →L[ℝ] ℝ}
    (h : ∀ j, L (Pi.single j 1) = L' (Pi.single j 1)) : L = L' := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hw : w = ∑ j, w j • (Pi.single j (1 : ℝ) : Fin k → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext m
    by_cases hm : m = j
    · subst hm; simp
    · simp [hm]
  rw [hw, map_sum, map_sum]
  simp only [map_smul, h]

theorem writeForm_single (G : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (b : (Fin k → ℝ) → (Fin k → ℝ))
    (Z : Fin k → ℝ) (j : Fin k) : writeForm G b Z (Pi.single j 1) = -(G.symm (b Z) j) := by
  have hneg : writeForm G b Z (Pi.single j 1) = -((∑ i, (G.symm (b Z) i) •
      (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)) (Pi.single j 1)) := rfl
  rw [hneg, show (∑ i, (G.symm (b Z) i) • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ))
      (Pi.single j 1) = ∑ i, G.symm (b Z) i * (Pi.single j (1 : ℝ) : Fin k → ℝ) i by simp]
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp

/-- RC4: a landscape with metric 𝖦 and potential V is exactly V having derivative -𝖦⁻¹b·dZ at
every point of U. -/
theorem isLandscape_iff (G : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (b : (Fin k → ℝ) → (Fin k → ℝ))
    (U : Set (Fin k → ℝ)) (V : (Fin k → ℝ) → ℝ) :
    IsLandscape G b U V ↔ ∀ Z ∈ U, HasFDerivAt V (writeForm G b Z) Z := by
  constructor
  · intro h Z hZ
    obtain ⟨hd, hb⟩ := h Z hZ
    have hf : fderiv ℝ V Z = writeForm G b Z := by
      refine clm_eq_of_single fun j ↦ ?_
      rw [writeForm_single, hb, map_neg, ContinuousLinearEquiv.symm_apply_apply]
      simp
    rw [← hf]
    exact hd.hasFDerivAt
  · intro h Z hZ
    refine ⟨(h Z hZ).differentiableAt, ?_⟩
    have hg : (fun j ↦ fderiv ℝ V Z (Pi.single j 1)) = -G.symm (b Z) := by
      funext j
      rw [(h Z hZ).fderiv, writeForm_single]
      simp
    rw [hg, map_neg, ContinuousLinearEquiv.apply_symm_apply, neg_neg]

theorem writeForm_continuousOn (G : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    {b : (Fin k → ℝ) → (Fin k → ℝ)} {U : Set (Fin k → ℝ)} (hb : ContinuousOn b U) :
    ContinuousOn (writeForm G b) U := by
  unfold writeForm
  refine (continuousOn_finsetSum _ fun j _ ↦ ?_).neg
  exact (((continuous_apply j).comp G.symm.continuous).comp_continuousOn hb).smul continuousOn_const

/-- RC4 (paragraph 2): for a family of average writes indexed by preparations, one landscape for
all exactly when the family is one function of the learned state on U (closure) whose
metric-weighted write has zero circulation around every closed polygon in U; a landscape's write
then has zero circulation around every closed piecewise smooth curve in U. -/
theorem landscape_iff_closure_circulation {ι : Type*} [Nonempty ι]
    (G : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (bfam : ι → (Fin k → ℝ) → (Fin k → ℝ))
    (U : Set (Fin k → ℝ)) (hU : IsOpen U) (hUc : IsConnected U)
    (hb : ∀ ρ, ContinuousOn (bfam ρ) U) :
    ((∃ V, ∀ ρ, IsLandscape G (bfam ρ) U V) ↔
      ∃ bbar : (Fin k → ℝ) → (Fin k → ℝ), (∀ ρ, ∀ Z ∈ U, bfam ρ Z = bbar Z) ∧
        ∀ a (γ : Path a a), PolygonIn U γ → ∫ᶜ x in γ, writeForm G bbar x = 0) ∧
    (∀ V, (∀ ρ, IsLandscape G (bfam ρ) U V) → ∀ ρ a (γ : Path a a),
      PieceSmoothIn (writeForm G (bfam ρ)) U γ → ∫ᶜ x in γ, writeForm G (bfam ρ) x = 0) := by
  have ρ0 : ι := Classical.arbitrary ι
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨V, hV⟩
    refine ⟨bfam ρ0, fun ρ Z hZ ↦ by rw [(hV ρ Z hZ).2, (hV ρ0 Z hZ).2], fun a γ hγ ↦ ?_⟩
    have h := (isLandscape_iff G (bfam ρ0) U V).mp (hV ρ0)
    rw [curveIntegral_polygon_exact (writeForm_continuousOn G (hb ρ0)) h hγ, sub_self]
  · rintro ⟨bbar, hcl, hcirc⟩
    have hbb : ContinuousOn bbar U := (hb ρ0).congr fun Z hZ ↦ (hcl ρ0 Z hZ).symm
    obtain ⟨V, hV⟩ := exact_of_polygon_circulation hU hUc (writeForm_continuousOn G hbb) hcirc
    refine ⟨V, fun ρ ↦ (isLandscape_iff G (bfam ρ) U V).mpr fun Z hZ ↦ ?_⟩
    have he : writeForm G (bfam ρ) Z = writeForm G bbar Z := by
      simp only [writeForm, hcl ρ Z hZ]
    rw [he]
    exact hV Z hZ
  · intro V hV ρ a γ hγ
    have h := (isLandscape_iff G (bfam ρ) U V).mp (hV ρ)
    rw [(curveIntegral_pieceSmooth_exact h hγ).2, sub_self]

end Landscape

end
end MindFormal
