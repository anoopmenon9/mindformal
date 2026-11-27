import MindFormal.Run.A630TwoRaces.Variation
set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter
open CountableScopeRepair
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J K : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  [Fintype K] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- A native coordinate block with nonzero original innovation cannot vanish
on an interval. This is pathwise on the QV full-measure set; it does not
condition the Brownian ground on a future disappearance event. -/
theorem native_block_not_zero_interval (a : A)
    (c : K → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hn : ∀ z ∈ instanceArgumentDomain,
      (fun k j ↦ (E.observed.member a).amplitude z (c k) j) ≠ 0)
    (u H : ℝ≥0) (hu : u < H) :
    ∀ᵐ ω ∂μ, ¬∀ t ∈ Icc u H, ∀ k, E.observed.path a t ω (c k) = 0 := by
  let b (k : K) : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ :=
    Pi.single (c k) 1
  have hr (k : K) (t : ℝ≥0) (ω : Ω) :
      CompleteProjection.read E a (b k) t ω = E.observed.path a t ω (c k) := by
    simp only [CompleteProjection.read, b, Pi.single_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (c k)]
    · simp
    · intro d _ hd
      simp only [hd, ite_false]
    · simp
  have hl (k : K) (t : ℝ≥0) (ω : Ω) (j : J) :
      CompleteProjection.loading E a (b k) (t,ω) j =
        (E.observed.member a).amplitude
          (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
          (c k) j := by
    simp only [CompleteProjection.loading, b, Pi.single_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (c k)]
    · simp
    · intro d _ hd
      simp only [hd, ite_false]
    · simp
  have hμ : MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc u H) ≠ 0 := by
    intro hz
    have hh := congrArg (fun m : Measure ℝ≥0 ↦ m univ) hz
    rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc] at hh
    change ENNReal.ofReal ((H : ℝ) - u) = 0 at hh
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (show (u : ℝ) < H from hu))).ne' hh
  have : NeBot (ae (MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc u H))) :=
    MeasureTheory.ae_neBot.mpr hμ
  filter_upwards [ae_all_iff.mpr fun k ↦
    A630TwoRaces.flat_read_loading_zero E a (b k) u H,
    E.observed.physical] with ω hz hp hc
  have hl (k : K) : ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc u H),
      ∀ j, (E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (c k) j = 0 := by
    have hf := hz k (fun t ht ↦ by
      rw [hr, hr, hc t ht k, hc u ⟨le_rfl,hu.le⟩ k])
    filter_upwards [hf] with t ht j
    simpa only [hl] using ht j
  obtain ⟨t, ht, _⟩ := ((ae_all_iff.mpr hl).and (ae_restrict_mem measurableSet_Ioc)).exists
  apply hn (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
    ⟨hp a t, E.observed.input_nonnegative t ω a, E.observed.rawMode_binary t ω a⟩
  funext k j
  exact ht k j

/-- One common full-measure set covers every positive open interval,
including intervals chosen from the observed native path. -/
theorem native_block_nonzero_every_interval (a : A)
    (c : K → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hn : ∀ z ∈ instanceArgumentDomain,
      (fun k j ↦ (E.observed.member a).amplitude z (c k) j) ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ u v : ℝ, 0 ≤ u → u < v →
      ∃ t ∈ Ioo u v, ∃ k, E.observed.path a t.toNNReal ω (c k) ≠ 0 := by
  have hr (p q : ℚ) : ∀ᵐ ω ∂μ,
      (p : ℝ).toNNReal < (q : ℝ).toNNReal →
      ¬∀ t ∈ Icc (p : ℝ).toNNReal (q : ℝ).toNNReal,
        ∀ k, E.observed.path a t ω (c k) = 0 := by
    by_cases h : (p : ℝ).toNNReal < (q : ℝ).toNNReal
    · exact (native_block_not_zero_interval E a c hn _ _ h).mono fun _ hω _ ↦ hω
    · exact .of_forall fun _ h' ↦ (h h').elim
  filter_upwards [ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun q ↦ hr p q]
    with ω h u v hu huv
  by_contra! hc
  obtain ⟨p, hup, hpv⟩ := exists_rat_btwn huv
  obtain ⟨q, hpq, hqv⟩ := exists_rat_btwn hpv
  have hp : 0 ≤ (p : ℝ) := hu.trans hup.le
  have hq : 0 ≤ (q : ℝ) := hp.trans hpq.le
  have hpq' : (p : ℝ).toNNReal < (q : ℝ).toNNReal := by
    change ((p : ℝ).toNNReal : ℝ) < ((q : ℝ).toNNReal : ℝ)
    simpa only [Real.coe_toNNReal _ hp, Real.coe_toNNReal _ hq] using hpq
  apply h p q hpq'
  intro t ht k
  have ht' : (t : ℝ) ∈ Ioo u v := by
    have htp : (p : ℝ) ≤ t := by
      simpa only [Real.coe_toNNReal _ hp] using (show
        ((p : ℝ).toNNReal : ℝ) ≤ t from ht.1)
    have htq : (t : ℝ) ≤ q := by
      simpa only [Real.coe_toNNReal _ hq] using (show
        (t : ℝ) ≤ (q : ℝ).toNNReal from ht.2)
    exact ⟨hup.trans_le htp, htq.trans_lt hqv⟩
  simpa only [Real.toNNReal_coe] using hc (t : ℝ) ht' k

/-- Every relation and every value block remains nonzero somewhere in each
open interval, under C2 itself. No scalar-noise rank premise is imposed on
individual value components. -/
theorem native_writes_nonzero_every_interval (a : A) :
    ∀ᵐ ω ∂μ, ∀ u v : ℝ, 0 ≤ u → u < v →
      (∀ i j, ∃ t ∈ Ioo u v, mindRelation (E.observed.path a t.toNNReal ω) i j ≠ 0) ∧
      (∀ i h, ∃ t ∈ Ioo u v, ∃ b,
        mindValue (E.observed.path a t.toNNReal ω) i b h ≠ 0) := by
  have hrel (i j : Fin (N a)) := native_block_nonzero_every_interval E a
    (fun _ : Unit ↦ .inl (i,j)) (fun z hz hh ↦
      (E.admitted a).relation_noise_present z hz i j (congrFun hh ()))
  have hval (i : Fin (N a)) (h : V a) := native_block_nonzero_every_interval E a
    (fun b : Fin (n a) ↦ .inr (.inr (.inl (i,b,h))))
    (fun z hz ↦ (E.admitted a).value_noise_present z hz i h)
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hrel i j,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun h ↦ hval i h] with ω hr hv u v hu huv
  constructor
  · intro i j
    obtain ⟨t,ht,k,hk⟩ := hr i j u v hu huv
    exact ⟨t,ht,hk⟩
  · intro i h
    exact hv i h u v hu huv

end
end MindFormal.CompanionNativeSupport
