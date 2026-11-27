import MindFormal.Tools.ItoStopping
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
Multiplication and elementary freezing for the integral on the ground's common filtration.
A bounded coefficient known at the beginning of an interval can be pulled outside the integral
on that interval, even when the integrand and coefficient read all the sources.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section Multiplication
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

theorem memLp_bounded_mul (g : α → ℝ) (hg : AEStronglyMeasurable g ν) (C : ℝ)
    (hb : ∀ᵐ x ∂ν, ‖g x‖ ≤ C) (f : Lp ℝ 2 ν) : MemLp (fun x ↦ g x * f x) 2 ν := by
  refine MemLp.of_le_mul (c := C) (Lp.memLp f) (hg.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Multiplication by an essentially bounded measurable real function on `L²`. -/
def boundedMulCLM (g : α → ℝ) (hg : AEStronglyMeasurable g ν) (C : ℝ)
    (hb : ∀ᵐ x ∂ν, ‖g x‖ ≤ C) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_bounded_mul g hg C hb f).toLp _
      map_add' := fun f k ↦ by
        apply Lp.ext
        filter_upwards [(memLp_bounded_mul g hg C hb (f + k)).coeFn_toLp,
          (memLp_bounded_mul g hg C hb f).coeFn_toLp,
          (memLp_bounded_mul g hg C hb k).coeFn_toLp,
          Lp.coeFn_add f k,
          Lp.coeFn_add ((memLp_bounded_mul g hg C hb f).toLp _)
            ((memLp_bounded_mul g hg C hb k).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_bounded_mul g hg C hb (c • f)).coeFn_toLp,
          (memLp_bounded_mul g hg C hb f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_bounded_mul g hg C hb f).toLp _)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply]
        simp only [smul_eq_mul]
        ring }
    C (fun f ↦ by
      change ‖(memLp_bounded_mul g hg C hb f).toLp _‖ ≤ C * ‖f‖
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(memLp_bounded_mul g hg C hb f).coeFn_toLp, hb] with x hx hb'
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right hb' (norm_nonneg _))

theorem coeFn_boundedMulCLM (g : α → ℝ) (hg : AEStronglyMeasurable g ν) (C : ℝ)
    (hb : ∀ᵐ x ∂ν, ‖g x‖ ≤ C) (f : Lp ℝ 2 ν) :
    ⇑(boundedMulCLM g hg C hb f) =ᵐ[ν] fun x ↦ g x * f x :=
  (memLp_bounded_mul g hg C hb f).coeFn_toLp

end Multiplication

namespace ItoFiltration
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The pointwise integrand of one bounded adapted elementary process. -/
theorem uncurry_elementary {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (Z : Ω → ℝ) (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    Function.uncurry ⇑(elementary hab hbT Z hZ hC).val =
      fun z ↦ (Set.Ioc a b).indicator (fun _ ↦ Z z.2) z.1 := by
  classical
  funext z
  let V := elementary hab hbT Z hZ hC
  change ⇑V.val z.1 z.2 = _
  rw [SimpleProcess.apply_eq]
  simp only [V, elementary, Set.indicator_zero, Pi.zero_apply, zero_add]
  rw [Finsupp.sum_single_index]
  · simp only [Set.indicator_apply]
    split_ifs <;> rfl

/-- The integral of an elementary process stopped at any deterministic time. -/
theorem itoAt_elementary [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) (t : ℝ≥0) :
    ⇑(itoAt hB j T t (emb μ T (elementary hab hbT Z hZ hC))) =ᵐ[μ]
      fun ω ↦ Z ω * (B j (min b t) ω - B j (min a t) ω) := by
  classical
  rw [itoAt_emb]
  filter_upwards [coeFn_stoppedLM hB j T t (elementary hab hbT Z hZ hC)] with ω hω
  rw [hω, simpleIto_apply]
  change (Finsupp.single (a, b) Z).sum
    (fun p v ↦ v ω * (B j (min p.2 t) ω - B j (min p.1 t) ω)) = _
  rw [Finsupp.sum_single_index]
  simp

/-- A coefficient switched on strictly after the time at which it is known. -/
def afterWeight (a : ℝ≥0) (Z : Ω → ℝ) : ℝ≥0 × Ω → ℝ :=
  fun z ↦ if a < z.1 then Z z.2 else 0

theorem measurable_afterWeight {a : ℝ≥0} {Z : Ω → ℝ} (hZ : Measurable[ℱ a] Z) :
    Measurable[ℱ.predictable] (afterWeight a Z) := by
  intro S hS
  have h1 := measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (hZ hS)
  have h2 := (measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := a)
    (s := (Set.univ : Set Ω)) MeasurableSet.univ).compl
  by_cases h0 : (0 : ℝ) ∈ S
  · have heq : afterWeight a Z ⁻¹' S = (Set.Ioi a ×ˢ (Z ⁻¹' S)) ∪
        (Set.Ioi a ×ˢ (Set.univ : Set Ω))ᶜ := by
      ext z
      by_cases hz : a < z.1 <;> simp [afterWeight, hz, h0]
    rw [heq]
    exact h1.union h2
  · have heq : afterWeight a Z ⁻¹' S = Set.Ioi a ×ˢ (Z ⁻¹' S) := by
      ext z
      by_cases hz : a < z.1 <;> simp [afterWeight, hz, h0]
    rw [heq]
    exact h1

omit mΩ in
theorem norm_afterWeight_le {a : ℝ≥0} {Z : Ω → ℝ} {C : ℝ}
    (hC : ∀ ω, |Z ω| ≤ C) (z : ℝ≥0 × Ω) : ‖afterWeight a Z z‖ ≤ C := by
  by_cases hz : a < z.1
  · simpa [afterWeight, hz, Real.norm_eq_abs] using hC z.2
  · simpa [afterWeight, hz] using (abs_nonneg (Z z.2)).trans (hC z.2)

/-- Multiplication on the predictable integrand space by a bounded coefficient after its
information time. The coefficient may depend on all Brownian sources. -/
def mulAfter (T a : ℝ≥0) (Z : Ω → ℝ) (hZ : Measurable[ℱ a] Z) {C : ℝ}
    (hC : ∀ ω, |Z ω| ≤ C) : Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact boundedMulCLM (afterWeight a Z) (measurable_afterWeight hZ).aestronglyMeasurable C
    (Eventually.of_forall (norm_afterWeight_le hC))

theorem coeFn_mulAfter (T a : ℝ≥0) (Z : Ω → ℝ) (hZ : Measurable[ℱ a] Z) {C : ℝ}
    (hC : ∀ ω, |Z ω| ≤ C) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ⇑(mulAfter T a Z hZ hC f) =ᵐ[predMeasure ℱ μ T] fun z ↦ afterWeight a Z z * f z := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact coeFn_boundedMulCLM (afterWeight a Z)
    (measurable_afterWeight hZ).aestronglyMeasurable C
    (Eventually.of_forall (norm_afterWeight_le hC)) f

/-- A bounded coefficient known at `a` can be pulled out of the integral after `a`.
This identity is proved by the predictable-rectangle extension on the common filtration. -/
theorem itoAt_mulAfter [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T t a : ℝ≥0) (Z : Ω → ℝ) (hZ : Measurable[ℱ a] Z) {C : ℝ}
    (hC : ∀ ω, |Z ω| ≤ C) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoAt hB j T t (mulAfter T a Z hZ hC f) =
      boundedMulCLM Z (hZ.mono (ℱ.le a) le_rfl).aestronglyMeasurable C
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)
        (itoAt hB j T t f - itoAt hB j T (min t a) f) := by
  classical
  let M : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := boundedMulCLM Z
    (hZ.mono (ℱ.le a) le_rfl).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)
  have heq := clm_ext_rect ((itoAt hB j T t).comp (mulAfter T a Z hZ hC))
    (M.comp (itoAt hB j T t - itoAt hB j T (min t a))) ?_
  · exact DFunLike.congr_fun heq f
  intro c d hcd hdT F hF
  simp only [ContinuousLinearMap.comp_apply, sub_apply]
  have hrhs : ⇑(M (itoAt hB j T t (emb μ T (rect hcd hdT hF)) -
      itoAt hB j T (min t a) (emb μ T (rect hcd hdT hF)))) =ᵐ[μ]
      fun ω ↦ Z ω * F.indicator (fun ω ↦ if max a c ≤ d then
        B j (min d t) ω - B j (min (max a c) t) ω else 0) ω := by
    filter_upwards [coeFn_boundedMulCLM Z _ C _
        (itoAt hB j T t (emb μ T (rect hcd hdT hF)) -
          itoAt hB j T (min t a) (emb μ T (rect hcd hdT hF))),
      Lp.coeFn_sub (itoAt hB j T t (emb μ T (rect hcd hdT hF)))
        (itoAt hB j T (min t a) (emb μ T (rect hcd hdT hF))),
      itoAt_rect hB j hcd hdT hF t, itoAt_rect hB j hcd hdT hF (min t a)]
      with ω h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
    by_cases hω : ω ∈ F
    · simp only [Set.indicator_of_mem hω]
      rw [increment_identity (fun s ↦ B j s ω) hcd]
    · simp [hω]
  by_cases hacd : max a c ≤ d
  · have hZF : Measurable[ℱ (max a c)] (F.indicator Z) :=
      (hZ.mono (ℱ.mono (le_max_left a c)) le_rfl).indicator (ℱ.mono (le_max_right a c) F hF)
    have hZFbound : ∀ ω, |F.indicator Z ω| ≤ C := by
      intro ω
      by_cases hω : ω ∈ F
      · simpa [hω] using hC ω
      · simpa [hω] using (abs_nonneg (Z ω)).trans (hC ω)
    have hmul : mulAfter T a Z hZ hC (emb μ T (rect hcd hdT hF)) =
        emb μ T (elementary hacd hdT (F.indicator Z) hZF hZFbound) := by
      apply Lp.ext
      filter_upwards [coeFn_mulAfter T a Z hZ hC (emb μ T (rect hcd hdT hF)),
        coeFn_emb T (rect hcd hdT hF),
        coeFn_emb T (elementary hacd hdT (F.indicator Z) hZF hZFbound)] with z h1 h2 h3
      rw [h1, h2, h3, uncurry_rect, uncurry_elementary]
      by_cases ha : a < z.1 <;> by_cases hc : c < z.1 <;> by_cases hd : z.1 ≤ d <;>
        by_cases hFz : z.2 ∈ F <;> simp [afterWeight, ha, hc, hd, hFz]
    rw [hmul]
    apply Lp.ext
    refine (itoAt_elementary hB j hacd hdT (F.indicator Z) hZF hZFbound t).trans ?_
    refine EventuallyEq.trans (Eventually.of_forall fun ω ↦ ?_) hrhs.symm
    by_cases hω : ω ∈ F <;> simp [hacd, hω]
  · have hmul : mulAfter T a Z hZ hC (emb μ T (rect hcd hdT hF)) = 0 := by
      apply Lp.ext
      filter_upwards [coeFn_mulAfter T a Z hZ hC (emb μ T (rect hcd hdT hF)),
        coeFn_emb T (rect hcd hdT hF), Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ T)]
        with z h1 h2 h3
      rw [h1, h2, h3, uncurry_rect]
      by_cases ha : a < z.1
      · have hz : z ∉ Set.Ioc c d ×ˢ F := by
          intro hz
          exact hacd ((max_lt ha hz.1.1).le.trans hz.1.2)
        simp [afterWeight, ha, hz]
      · simp [afterWeight, ha]
    rw [hmul, map_zero]
    apply Lp.ext
    refine (Lp.coeFn_zero ℝ 2 μ).trans ?_
    refine EventuallyEq.trans (Eventually.of_forall fun ω ↦ ?_) hrhs.symm
    simp [hacd]

/-- A coefficient restricted to one deterministic time interval. -/
def bandWeight (a b : ℝ≥0) (Z : Ω → ℝ) : ℝ≥0 × Ω → ℝ :=
  fun z ↦ (Set.Ioc a b).indicator (fun _ ↦ Z z.2) z.1

omit mΩ in
theorem bandWeight_eq_sub {a b : ℝ≥0} (hab : a ≤ b) (Z : Ω → ℝ) :
    bandWeight a b Z = afterWeight a Z - afterWeight b Z := by
  funext z
  by_cases ha : a < z.1 <;> by_cases hb : b < z.1
  · simp [bandWeight, afterWeight, ha, hb, not_le.mpr hb]
  · simp [bandWeight, afterWeight, ha, hb, not_lt.mp hb]
  · exact (ha (hab.trans_lt hb)).elim
  · simp [bandWeight, afterWeight, ha, hb]

theorem measurable_bandWeight {a b : ℝ≥0} (hab : a ≤ b) {Z : Ω → ℝ}
    (hZ : Measurable[ℱ a] Z) : Measurable[ℱ.predictable] (bandWeight a b Z) := by
  rw [bandWeight_eq_sub hab]
  exact (measurable_afterWeight hZ).sub (measurable_afterWeight (hZ.mono (ℱ.mono hab) le_rfl))

/-- Multiplication by a bounded coefficient over `(a,b]`. -/
def mulBand (T : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T) :=
  mulAfter T a Z hZ hC - mulAfter T b Z (hZ.mono (ℱ.mono hab) le_rfl) hC

theorem coeFn_mulBand (T : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ⇑(mulBand T hab Z hZ hC f) =ᵐ[predMeasure ℱ μ T] fun z ↦ bandWeight a b Z z * f z := by
  filter_upwards [coeFn_mulAfter T a Z hZ hC f,
    coeFn_mulAfter T b Z (hZ.mono (ℱ.mono hab) le_rfl) hC f,
    Lp.coeFn_sub (mulAfter T a Z hZ hC f)
      (mulAfter T b Z (hZ.mono (ℱ.mono hab) le_rfl) hC f)] with z h1 h2 h3
  change ((mulAfter T a Z hZ hC f - mulAfter T b Z _ hC f) : Lp ℝ 2 _) z = _
  rw [h3, Pi.sub_apply, h1, h2, bandWeight_eq_sub hab, Pi.sub_apply, sub_mul]

/-- **Bounded adapted multiplication on a time interval**, for an arbitrary predictable
`L²` integrand on the common filtration. -/
theorem itoAt_mulBand [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T t : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoAt hB j T t (mulBand T hab Z hZ hC f) =
      boundedMulCLM Z (hZ.mono (ℱ.le a) le_rfl).aestronglyMeasurable C
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)
        (itoAt hB j T (min t b) f - itoAt hB j T (min t a) f) := by
  change itoAt hB j T t (mulAfter T a Z hZ hC f - mulAfter T b Z _ hC f) = _
  rw [map_sub, itoAt_mulAfter, itoAt_mulAfter, ← map_sub]
  congr 1
  abel

theorem coeFn_itoAt_mulBand [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T t : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ⇑(itoAt hB j T t (mulBand T hab Z hZ hC f)) =ᵐ[μ] fun ω ↦ Z ω *
      ((itoAt hB j T (min t b) f : Ω → ℝ) ω - (itoAt hB j T (min t a) f : Ω → ℝ) ω) := by
  rw [itoAt_mulBand]
  filter_upwards [coeFn_boundedMulCLM Z (hZ.mono (ℱ.le a) le_rfl).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))
    (itoAt hB j T (min t b) f - itoAt hB j T (min t a) f),
    Lp.coeFn_sub (itoAt hB j T (min t b) f) (itoAt hB j T (min t a) f)] with ω h1 h2
  rw [h1, h2, Pi.sub_apply]

end ItoFiltration
end
end MindFormal
